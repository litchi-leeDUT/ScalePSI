CXX := g++
CXXFLAGS := -O3 -std=c++20 -march=native -mpclmul -maes -mavx2 -msha -fopenmp -Wall -Wextra -Wno-unused-parameter
LDFLAGS := -lcrypto -lpthread -fopenmp

all: build/scalepsi build/ablation

build/scalepsi: src/main.cpp src/gf128.hpp src/crypto.hpp src/net.hpp src/cuckoo.hpp src/params.hpp src/state.hpp src/offline.hpp src/online.hpp
	mkdir -p build
	$(CXX) $(CXXFLAGS) src/main.cpp -o build/scalepsi $(LDFLAGS)

build/ablation: src/ablation.cpp src/gf128.hpp src/crypto.hpp src/net.hpp src/cuckoo.hpp src/params.hpp src/state.hpp src/offline.hpp src/online.hpp
	mkdir -p build
	$(CXX) $(CXXFLAGS) src/ablation.cpp -o build/ablation $(LDFLAGS)

clean:
	rm -rf build
