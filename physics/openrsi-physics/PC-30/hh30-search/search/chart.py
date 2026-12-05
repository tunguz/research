"""Quadratic change of coordinates near a hyperbolic fixed point for numerical placement."""
from qmap import *
class Chart:
    def __init__(self,f):
        self.f=f; self.V=fl(np.array([f['u'],f['s']]).T)
        J=np.linalg.solve(self.V,fl(f['J'])@self.V)
        self.lam=J[0,0];j1,j2=J.diagonal()
        H=np.einsum('ai,ilr,lb,rc->abc',np.linalg.inv(self.V),f['H'],self.V,self.V)
        q=np.stack((.5*H[:,0,0],.5*(H[:,0,1]+H[:,1,0]),.5*H[:,1,1]),axis=1)
        self.G=q/(np.array([j1**2,j1*j2,j2**2])[None,:]-J.diagonal()[:,None])
    def value(self,a):
        x,y=a
        return a+self.G@np.array([x*x,x*y,y*y])
    def jac(self,a):
        x,y=a
        return np.eye(2)+self.G@np.array([[2*x,0.],[y,x],[0.,2*y]])
    def inverse(self,p):
        a=p.copy()
        for _ in range(4):a+=p-self.value(a)
        return a
    def local(self,n):
        f=self.f
        p=np.array([fl(coordinates(z,f['u'],f['s'])) for z in [n['c']-f['c'],n['u'],n['s']]])
        return self.transform(p)
    def transform(self,p):
        a=self.inverse(p[0]);V=np.linalg.solve(self.jac(a),p[1:].T).T
        return np.vstack((a,V))
    def physical(self,box):
        f=self.f
        a=box[0];u,s=(self.jac(a)@box[1:].T).T
        w=self.value(a)
        return dict(c=f['c']+f['u']*w[0]+f['s']*w[1],u=f['u']*u[0]+f['s']*u[1],s=f['u']*s[0]+f['s']*s[1])
def chart(f):
    if '_chart' not in f:f['_chart']=Chart(f)
    return f['_chart']
