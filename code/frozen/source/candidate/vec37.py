"""Bit-exact binary maps. Public length dependent; no timing guarantee."""
import numpy as np
from registered import to,le,check,bits,columns,combine,project
def transpose(v,m):
    n=m//8
    a=np.frombuffer(b''.join(le(u,n) for u in v),dtype=np.uint8).reshape(128,n)
    return np.packbits(np.unpackbits(a,axis=1,bitorder='little').T,axis=1,bitorder='little').tobytes()

def transform(seed,inputs,m,d,strip=False):
    # For small columns use a four-bit lookup table per group of input bits.
    # A row of the reversed Toeplitz matrix starting at i consists of d consecutive bits.
    check(m%8==d%8==0)
    def raw(x,n):
        if strip:return le(x & ((1<<m)-1),n)
        return le(x,n)
    Q=np.frombuffer(b''.join(raw(x,m//8) for x in inputs),dtype='u1').reshape(len(inputs),m//8)
    root=np.unpackbits(np.frombuffer(seed,dtype='u1'),bitorder='little')
    mat=np.lib.stride_tricks.sliding_window_view(root,d)[:m]
    cols=np.packbits(mat,bitorder='little',axis=1).reshape(m//4,4,d//8)
    T=np.empty((m//4,16,d//8),dtype='u1');T[:,0,:]=0
    for j in range(4):
        n=1<<j
        np.bitwise_xor(T[:,:n,:],cols[:,j:j+1,:],out=T[:,n:2*n,:])
    loc=np.arange(m//8)*2
    p=np.bitwise_xor.reduce(T[loc,Q&15],axis=1)
    p^=np.bitwise_xor.reduce(T[loc+1,Q>>4],axis=1)
    buf=p.tobytes()
    return [to(buf[i:i+d//8]) for i in range(0,len(buf),d//8)]
def verify():
    from secrets import randbits,token_bytes
    import cascade
    for m in [8,128,248,496,3584,8192,16384]:
        seed=token_bytes(bits(m+79));r=randbits(m+80)
        v=[r,0,(1<<m)-1,1<<m,1<<(m-1),1,(1<<(m+80))-1]
        T=cascade.toeplitz(to(seed),m,80)
        check(transform(seed,v,m,80,True)==[cascade.response(T,u,m)^(u>>m) for u in v])
        x=[randbits(m) for _ in range(128)]
        check(transpose(x,m)==cascade.transpose(x,m))
    for m in [128,208,288]:
        t=token_bytes(bits(m+127));mat=columns(to(t),m,128)
        for w in [128,248,496,32768]:
            rows=[randbits(w) for i in range(m)]
            words=np.frombuffer(b''.join(le(q,w//8) for q in rows),dtype='u1').reshape(m,w//8)
            source=np.packbits(np.unpackbits(words,axis=1,bitorder='little').T,axis=1,bitorder='little')
            src=[to(b.tobytes()) for b in source[:min(w,512)]]
            check(transform(t,src,m,128)==[combine(mat,x) for x in src])
            check(project_fast(t,rows,m,w)==project(mat,rows))
    print('verified transform, bit order, projection and transpose')
def project_fast(seed,rows,L,w):
    # For m-bit words, a 1 in seed position j contributes word i to output j-i.
    if w>1024:
        lo=(1<<w)-1
        return project(columns(to(seed),L,128),[x&lo for x in rows])
    packed=to(b''.join(le(x&((1<<w)-1),w//8) for x in reversed(rows)))
    out=0
    r=to(seed)&((1<<(L+127))-1)
    # Only retain the 128 central coefficients of the XOR convolution.
    while r:
        b=r&-r
        shift=b.bit_length()-L
        out^=(packed<<(w*shift) if shift>=0 else packed>>(-w*shift))
        r^=b
    data=le(out&((1<<(w*128))-1),w*16)
    return [to(data[i:i+w//8]) for i in range(0,len(data),w//8)]
if __name__=='__main__':verify()
