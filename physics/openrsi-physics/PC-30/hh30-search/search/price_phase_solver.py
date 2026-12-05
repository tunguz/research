import numpy as np
from scipy.optimize import minimize
from scatter import endpoints
def phases(model,origin,w,power):
    l,C,A,_,_=model;n=np.array([101,98])
    def g(x):
        t=x[:4].reshape(2,2);lo,hi,*_=endpoints(l,C,A,t,n,0)
        wt=w*((t[:,0]-t[:,1])/(origin[:,0]-origin[:,1]))[:,None]**power
        return ((hi-lo)/wt).ravel()
    x=np.r_[origin.ravel(),.97]
    res=minimize(lambda x:-x[-1],x,method='SLSQP',bounds=[(z-.025,z+.025) for z in x[:4]]+[(.1,3)],constraints=[dict(type='ineq',fun=lambda x:g(x)-x[-1])],options={'ftol':3e-12,'maxiter':180})
    print('new phases',res.x[:4],'estimated gains',g(res.x),flush=True)
    return res.x[:4].reshape(2,2)
