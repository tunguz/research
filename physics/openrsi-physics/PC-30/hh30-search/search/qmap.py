from hh import lib
from mpmath import mp
import numpy as np
import ctypes as ct
mp.dps=55
def vv(*x):
    return np.array(x,dtype=object)
def cv(x):
    return np.array([mp.mpf(float(a)) for a in x],dtype=object)
def dot(x,y):
    return x[0]*y[0]+x[1]*y[1]
def cross(x,y):
    return x[0]*y[1]-x[1]*y[0]
def length(x):
    return mp.sqrt(dot(x,x))
def normalize(x):
    return x/length(x)
def coordinates(x,u,s):
    d=cross(u,s)
    return vv(cross(x,s)/d,cross(u,x)/d)
def fl(x):
    return np.asarray(x,dtype=float)
class QMap:
    def __init__(self,energy):
        self.E=mp.mpf(str(energy))
        self.eb=mp.nstr(self.E,53).encode()
        self.mem={}
    def __call__(self,p,jac=False,halves=2,time=False,rot=0):
        key=(*p,halves,rot)
        if key in self.mem and (not jac or self.mem[key][1] is not None):
            z,A,t=self.mem[key]
        else:
            buf=ct.create_string_buffer(64*7)
            fn=lib.rotq if rot else lib.mapq
            ret=fn(self.eb,*(mp.nstr(v,52).encode() for v in p),rot or halves,int(jac),buf)
            if ret:raise ValueError(('map failed',ret,p))
            a=[mp.mpf(buf.raw[k*64:(k+1)*64].split(b'\0')[0].decode()) for k in range(7 if jac else 3)]
            z,A,t=vv(*a[:2]),np.array(a[2:6],dtype=object).reshape(2,2) if jac else None,a[-1]
            self.mem[key]=z,A,t
        out=(z,A) if jac else (z,)
        if time:out+=(t,)
        return out if len(out)>1 else out[0]
    def fixed(self,f0):
        f=cv(f0)
        for j in range(4):
            z,A=self(f,True)
            e=z-f
            if length(e)<mp.mpf('1e-32'):break
            B=A-np.eye(2)
            f-=coordinates(e,*B.T)
        return f
def eig(A):
    t=A[0,0]+A[1,1]; d=cross(*A.T)
    lam=(t+mp.sqrt(t*t-4*d))/2
    dirs=[]
    for v in [lam,d/lam]:
        p,q=vv(A[0,1],v-A[0,0]),vv(v-A[1,1],A[1,0])
        dirs.append(normalize(p if length(p)>length(q) else q))
    return lam,*dirs
