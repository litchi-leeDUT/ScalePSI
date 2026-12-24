#pragma once
#include <cstdint>
#include <cstring>
#include <string>
#include <vector>
#include <array>
#include <thread>
#include <chrono>
#include <fstream>
#include <sstream>
#include <stdexcept>
#include <iostream>
#include <sys/types.h>
#include <sys/socket.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <arpa/inet.h>
#include <netdb.h>
#include <unistd.h>

namespace scalepsi {

constexpr size_t MAX_FRAME_PAYLOAD = 1ULL << 22; // 4 MiB max payload per paper Sec 9.1

struct StageStats {
    std::string name;
    uint64_t records_sent = 0;
    uint64_t records_recv = 0;
    uint64_t frames_sent = 0;
    uint64_t frames_recv = 0;
    uint64_t wire_bytes_sent = 0; // includes 12-byte frame headers
    uint64_t wire_bytes_recv = 0;
    uint64_t rounds = 0;
    double wall_ms = 0.0;
};

inline uint64_t read_peak_rss_kb() {
    std::ifstream f("/proc/self/status");
    std::string line;
    while (std::getline(f, line)) {
        if (line.rfind("VmHWM:", 0) == 0) {
            std::istringstream iss(line.substr(6));
            uint64_t kb = 0;
            iss >> kb;
            return kb;
        }
    }
    return 0;
}

class TcpChannel {
public:
    int fd = -1;
    char role = 'A'; // 'A' = Alice (server), 'B' = Bob (client)
    bool parallel_mode = true;
    uint32_t next_tx_frame = 0;
    uint32_t next_rx_frame = 0;

    std::vector<StageStats> stages;
    int cur_stage = -1;
    std::chrono::steady_clock::time_point stage_start;

    // Track last sender to count interactive rounds
    int last_dir = 0; // 0 = none, 1 = sent, 2 = recv, 3 = parallel exchange

    TcpChannel(char r, bool par = true) : role(r), parallel_mode(par) {}
    ~TcpChannel() { close_sock(); }

    void close_sock() {
        if (fd >= 0) {
            ::close(fd);
            fd = -1;
        }
    }

    static void set_nodelay(int s) {
        int flag = 1;
        setsockopt(s, IPPROTO_TCP, TCP_NODELAY, &flag, sizeof(flag));
        int buf = 4 * 1024 * 1024;
        setsockopt(s, SOL_SOCKET, SO_SNDBUF, &buf, sizeof(buf));
        setsockopt(s, SOL_SOCKET, SO_RCVBUF, &buf, sizeof(buf));
    }

    void listen_and_accept(const std::string& bind_ip, uint16_t port) {
        int srv = socket(AF_INET, SOCK_STREAM, 0);
        if (srv < 0) throw std::runtime_error("socket() failed");
        int opt = 1;
        setsockopt(srv, SOL_SOCKET, SO_REUSEADDR, &opt, sizeof(opt));
        sockaddr_in addr{};
        addr.sin_family = AF_INET;
        addr.sin_port = htons(port);
        inet_pton(AF_INET, bind_ip.c_str(), &addr.sin_addr);
        if (bind(srv, reinterpret_cast<sockaddr*>(&addr), sizeof(addr)) < 0) {
            ::close(srv);
            throw std::runtime_error("bind() failed on port " + std::to_string(port));
        }
        if (listen(srv, 1) < 0) {
            ::close(srv);
            throw std::runtime_error("listen() failed");
        }
        fd = accept(srv, nullptr, nullptr);
        ::close(srv);
        if (fd < 0) throw std::runtime_error("accept() failed");
        set_nodelay(fd);
    }

    void connect_to(const std::string& host, uint16_t port, int retries = 100) {
        addrinfo hints{}, *res = nullptr;
        hints.ai_family = AF_INET;
        hints.ai_socktype = SOCK_STREAM;
        std::string port_s = std::to_string(port);
        for (int attempt = 0; attempt < retries; ++attempt) {
            if (getaddrinfo(host.c_str(), port_s.c_str(), &hints, &res) == 0 && res) {
                int s = socket(res->ai_family, res->ai_socktype, res->ai_protocol);
                if (s >= 0) {
                    if (connect(s, res->ai_addr, res->ai_addrlen) == 0) {
                        freeaddrinfo(res);
                        fd = s;
                        set_nodelay(fd);
                        return;
                    }
                    ::close(s);
                }
                freeaddrinfo(res);
            }
            std::this_thread::sleep_for(std::chrono::milliseconds(50));
        }
        throw std::runtime_error("connect() failed to " + host + ":" + port_s);
    }

    void begin_stage(const std::string& name) {
        end_stage();
        StageStats st;
        st.name = name;
        stages.push_back(st);
        cur_stage = (int)stages.size() - 1;
        last_dir = 0;
        stage_start = std::chrono::steady_clock::now();
    }

    void end_stage() {
        if (cur_stage >= 0) {
            auto now = std::chrono::steady_clock::now();
            stages[cur_stage].wall_ms = std::chrono::duration<double, std::milli>(now - stage_start).count();
            cur_stage = -1;
        }
    }

    static void write_be32(uint8_t* p, uint32_t v) {
        p[0] = (uint8_t)(v >> 24);
        p[1] = (uint8_t)(v >> 16);
        p[2] = (uint8_t)(v >> 8);
        p[3] = (uint8_t)v;
    }
    static uint32_t read_be32(const uint8_t* p) {
        return ((uint32_t)p[0] << 24) | ((uint32_t)p[1] << 16) | ((uint32_t)p[2] << 8) | (uint32_t)p[3];
    }

    void send_raw(const uint8_t* p, size_t n) {
        size_t off = 0;
        while (off < n) {
            ssize_t w = ::send(fd, p + off, n - off, MSG_NOSIGNAL);
            if (w <= 0) throw std::runtime_error("TCP send failed (peer aborted)");
            off += (size_t)w;
        }
    }

    void recv_raw(uint8_t* p, size_t n) {
        size_t off = 0;
        while (off < n) {
            ssize_t r = ::recv(fd, p + off, n - off, 0);
            if (r <= 0) throw std::runtime_error("TCP recv failed (peer aborted)");
            off += (size_t)r;
        }
    }

    // Send a framed logical record (split into <= 4 MiB chunks with 12-byte BE headers)
    void send_record(const uint8_t* data, size_t len) {
        if (cur_stage >= 0) {
            if (last_dir != 1) { stages[cur_stage].rounds++; last_dir = 1; }
            stages[cur_stage].records_sent++;
        }
        send_record_impl(data, len);
    }

    void send_record_impl(const uint8_t* data, size_t len) {
        size_t off = 0;
        uint64_t frames = 0;
        do {
            size_t chunk = std::min(MAX_FRAME_PAYLOAD, len - off);
            uint8_t hdr[12];
            write_be32(hdr, next_tx_frame++);
            write_be32(hdr + 4, (uint32_t)(uint8_t)role);
            write_be32(hdr + 8, (uint32_t)chunk);
            send_raw(hdr, 12);
            if (chunk > 0) send_raw(data + off, chunk);
            off += chunk;
            frames++;
        } while (off < len);
        if (cur_stage >= 0) {
            stages[cur_stage].frames_sent += frames;
            stages[cur_stage].wire_bytes_sent += len + 12 * frames;
        }
    }

    void recv_record(uint8_t* dst, size_t expected_len) {
        if (cur_stage >= 0) {
            if (last_dir != 2) { stages[cur_stage].rounds++; last_dir = 2; }
            stages[cur_stage].records_recv++;
        }
        recv_record_impl(dst, expected_len);
    }

    void recv_record_impl(uint8_t* dst, size_t expected_len) {
        char peer = (role == 'A') ? 'B' : 'A';
        size_t off = 0;
        uint64_t frames = 0;
        do {
            uint8_t hdr[12];
            recv_raw(hdr, 12);
            uint32_t fno = read_be32(hdr);
            uint32_t snd = read_be32(hdr + 4);
            uint32_t len = read_be32(hdr + 8);
            if (fno != next_rx_frame++ || snd != (uint32_t)(uint8_t)peer ||
                len > MAX_FRAME_PAYLOAD || off + len > expected_len) {
                throw std::runtime_error("Frame header mismatch (malicious framing)");
            }
            if (len > 0) recv_raw(dst + off, len);
            off += len;
            frames++;
        } while (off < expected_len);
        if (cur_stage >= 0) {
            stages[cur_stage].frames_recv += frames;
            stages[cur_stage].wire_bytes_recv += expected_len + 12 * frames;
        }
    }

    // Full-duplex simultaneous exchange (1 parallel RTT when parallel_mode=true,
    // or Alice-then-Bob serialized when parallel_mode=false for ablation comparison!)
    void exchange_record(const uint8_t* tx, size_t tx_len, uint8_t* rx, size_t rx_len) {
        if (!parallel_mode) {
            if (role == 'A') {
                send_record(tx, tx_len);
                recv_record(rx, rx_len);
            } else {
                recv_record(rx, rx_len);
                send_record(tx, tx_len);
            }
            return;
        }
        if (cur_stage >= 0) {
            stages[cur_stage].rounds++;
            stages[cur_stage].records_sent++;
            stages[cur_stage].records_recv++;
            last_dir = 3;
        }
        std::exception_ptr tx_err;
        std::thread sender([&]() {
            try { send_record_impl(tx, tx_len); }
            catch (...) { tx_err = std::current_exception(); }
        });
        std::exception_ptr rx_err;
        try { recv_record_impl(rx, rx_len); }
        catch (...) { rx_err = std::current_exception(); }
        sender.join();
        if (rx_err) std::rethrow_exception(rx_err);
        if (tx_err) std::rethrow_exception(tx_err);
    }

    template <typename T>
    void send_vec(const std::vector<T>& v) {
        send_record(reinterpret_cast<const uint8_t*>(v.data()), v.size() * sizeof(T));
    }
    template <typename T>
    std::vector<T> recv_vec(size_t count) {
        std::vector<T> v(count);
        recv_record(reinterpret_cast<uint8_t*>(v.data()), count * sizeof(T));
        return v;
    }
    template <typename T>
    std::vector<T> exchange_vec(const std::vector<T>& tx, size_t rx_count) {
        std::vector<T> rx(rx_count);
        exchange_record(reinterpret_cast<const uint8_t*>(tx.data()), tx.size() * sizeof(T),
                        reinterpret_cast<uint8_t*>(rx.data()), rx_count * sizeof(T));
        return rx;
    }
};

} // namespace scalepsi
