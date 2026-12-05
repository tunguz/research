from pathlib import Path
import ctypes as ct
import numpy as np
import scipy.optimize as so

lib=ct.CDLL(str(Path(__file__).resolve().with_name('map.so')))
pd=ct.POINTER(ct.c_double)
lib.mapd.argtypes=[ct.c_double]*3+[ct.c_int]*2+[pd]
lib.mapq.argtypes=[ct.c_char_p]*3+[ct.c_int]*2+[ct.c_void_p]

lib.rotd.argtypes=lib.mapd.argtypes
lib.rotq.argtypes=lib.mapq.argtypes

class Map:
    def __init__(self, energy):
        self.E=float(energy)
    def __call__(self,p,jac=False,halves=2,time=False,rot=0):
        buf=np.empty(7 if jac else 3)
        fn=lib.rotd if rot else lib.mapd
        status=fn(self.E,*p,rot or halves,jac,buf.ctypes.data_as(pd))
        if status:
            raise ValueError(('invalid point or time',p,status))
        vals=(buf[:2],buf[2:6].reshape(2,2)) if jac else (buf[:2],)
        if time:vals+=(buf[-1],)
        return vals if len(vals)>1 else vals[0]
    def fixed(self,p,period=1):
        def f(z):
            try:
                c,A=self(z,jac=True,halves=2*period)
                return c-z,A-np.eye(2)
            except ValueError:
                return np.ones(2)*100, -np.eye(2)
        sol=so.root(f,p,jac=True,tol=1e-12)
        if np.linalg.norm(sol.fun)<3e-13:
            return sol.x
    def inverse(self,p,jac=False):
        r=np.array([1,-1])
        if jac:
            z,A=self(r*p,True)
            return z*r,(r[:,None]*A)*r
        return self(r*p)*r

def scan_fixed(P):
    points=[]
    for y in np.linspace(-1,1,13)*np.sqrt(2*P.E):
        for q in np.linspace(-1,1,13)*np.sqrt(2*P.E):
            if 2*P.E-y*y-q*q+2*y**3/3<.001:continue
            z=P.fixed([y,q])
            if z is not None and all(np.linalg.norm(z-w)>1e-6 for w in points):points.append(z)
    for z in sorted(points,key=lambda z:z[0]):
        f,J=P(z,True)
        print(z, np.linalg.eigvals(J), 'half', P(z,halves=1))
if __name__=='__main__':
    import sys
    scan_fixed(Map(float(sys.argv[1])))
