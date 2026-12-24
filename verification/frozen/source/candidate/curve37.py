"""Synthetic local protocol test, P-256 operations via the local OpenSSL provider.
No persistent keys. This Python test harness makes no timing-safety claim."""
import ctypes as C
from pathlib import Path
from hashlib import shake_256
import secrets,sys,ctypes.util
lib=Path(sys.executable).parent/'DLLs/libcrypto-3-x64.dll'
ssl=C.CDLL(str(lib) if lib.is_file() else ctypes.util.find_library("crypto"))
P=C.c_void_p
I=C.c_int
L=C.c_size_t
def bind(name,r,*ts):
    x=getattr(ssl,name)
    x.argtypes=list(ts)
    x.restype=r
    return x
def good(x):
    if not x: raise ValueError('curve operation')
    return x
ctx=good(bind('BN_CTX_new',P)())
grp=good(bind('EC_GROUP_new_by_curve_name',P,I)(bind('OBJ_sn2nid',I,C.c_char_p)(b'prime256v1')))
new=bind('EC_POINT_new',P,P)
free=bind('EC_POINT_clear_free',None,P)
read=bind('EC_POINT_oct2point',I,P,P,C.c_char_p,L,P)
write=bind('EC_POINT_point2oct',L,P,P,I,P,L,P)
invert=bind('EC_POINT_invert',I,P,P,P)
plus=bind('EC_POINT_add',I,P,P,P,P,P)
mul=bind('EC_POINT_mul',I,P,P,P,P,P,P)
bn=bind('BN_bin2bn',P,C.c_char_p,I,P)
erase=bind('BN_clear_free',None,P)
clear=bind('ERR_clear_error',None)
order=0xffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551
def enc(p):
    dst=C.create_string_buffer(33)
    size=write(grp,p,2,dst,33,ctx)
    if size==1 and dst.raw[0]==0:return bytes(33)
    if size!=33: raise ValueError('point size')
    return dst.raw
def dec(b):
    if len(b)!=33:raise ValueError('point length')
    p=good(new(grp))
    x=b'\0' if b==bytes(33) else b
    if read(grp,p,x,len(x),ctx)!=1 or enc(p)!=b:
        free(p);clear();raise ValueError('point encoding')
    return p
def add(a,b,sub=False):
    p=dec(a)
    try:
        q=dec(b)
        try:
            if sub:good(invert(grp,q,ctx))
            good(plus(grp,p,p,q,ctx))
            return enc(p)
        finally:free(q)
    finally:free(p)
def scale(x,a=None):
    if not 0<=x<order:raise ValueError('scalar')
    y=good(new(grp));n=good(bn(x.to_bytes(32,'big'),32,None))
    q=None
    try:
        if a is not None:q=dec(a)
        good(mul(grp,y,n if a is None else None,q,None if a is None else n,ctx))
        return enc(y)
    finally:
        if q:free(q)
        erase(n);free(y)
def pub(label):
    # Try canonical compressed encodings, never hash to a known discrete log.
    for j in range(1024):
        data=shake_256(b'SP37/base/parameter/'+label+j.to_bytes(4,'big')).digest(33)
        b=bytes([2+(data[0]&1)])+data[1:]
        try:p=dec(b)
        except ValueError:continue
        free(p)
        return b
    raise ValueError('parameter rejection')
def params(direction):
    if direction not in (b'A',b'B'):raise ValueError('direction')
    return tuple(pub(direction+b'/'+label) for label in (b'h',b'U',b'T'))
def bx(a,b):
    if len(a)!=len(b):raise ValueError('width')
    return bytes(x^y for x,y in zip(a,b))
def mask(sid,i,b,pk,z,key,n):
    return shake_256(b'SP37/ot/pad/'+sid+i.to_bytes(4,'big')+bytes([b])+pk+z+key+n.to_bytes(4,'big')).digest(n)
def query(par,b):
    h,u,t=par
    if b not in (0,1):raise ValueError('choice')
    r=secrets.randbelow(order)
    B=scale(r);D=scale(r,h)
    if b:B=add(B,u);D=add(D,t)
    return r,B+D
def reply(par,sid,i,pk,m0,m1):
    if len(pk)!=66 or not len(m0)==len(m1):raise ValueError('query')
    h,u,t=par
    B,D=pk[:33],pk[33:]
    a,b=secrets.randbelow(order),secrets.randbelow(order)
    z=add(scale(a),scale(b,h))
    def part(k,x,y,m):
        key=add(scale(a,x),scale(b,y))
        return bx(m,mask(sid,i,k,pk,z,key,len(m)))
    return z+part(0,B,D,m0)+part(1,add(B,u,True),add(D,t,True),m1)
def obtain(sid,i,pk,r,b,res,n):
    if len(res)!=33+2*n:raise ValueError('response')
    z=res[:33]
    return bx(res[33+b*n:33+(b+1)*n],mask(sid,i,b,pk,z,scale(r,z),n))
