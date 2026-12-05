"""Price each corner displacement by transporting the action derivative from its saddle.
The LP keeps both signs of each curvature bound when a face turns through zero curvature.
"""
import argparse
import pickle
import warnings
import numpy as np
from scipy.optimize import linprog, OptimizeWarning

from secant_shape import Secants
from chart import chart
from qmap import coordinates, cross, fl

class Prices(Secants):
    def __init__(self,data,datum,pre,j,radius,k):
        super().__init__(data,datum,pre,j,radius,k)
        self.price=np.empty((len(self.arc)-1,2,2))
        for side,key in enumerate(['plus','minus']):
            pts=[r[key] for r in self.arc]
            for end in [0,1]:
                fi=(j+end)%2
                f=data['fixed'][fi]
                frame=chart(f)
                x=frame.inverse(fl(coordinates(pts[-1 if end else 0]-f['c'],f['u'],f['s'])))
                sign=np.sign(float(coordinates(data['refs'][fi][2]-f['c'],f['u'],f['s'])[0]*coordinates(data['refs'][1-fi][-3]-f['c'],f['u'],f['s'])[1]))
                row=sign*abs(float(cross(f['u'],f['s'])))*np.linalg.solve((frame.V@frame.jac(x)).T,x[::-1])/self.amp
                if end:
                    for i in range(len(pts)-2,self.m-1,-1):
                        self.price[i,side]=row
                        row=row@self.J[i,side]
                else:
                    for i in range(self.m):
                        row=np.linalg.solve(self.J[i,side].T,row)
                        self.price[i,side]=row

    def signed(self,v):
        _,_,_,u,s=self.vec(v)
        F=np.linalg.inv(np.stack([u[1:],s[1:]],axis=2))
        val=[]
        for i,z,t,sg in [(0,s,u[1:],1.),(1,u,-s[1:],-1.)]:
            curvature=np.einsum('ia,isabc,ib,ic->is',F[:,i],self.H,z[:-1],z[:-1])*np.array([1.,-1.])*sg
            rate=np.einsum('isa,ia->is',self.price,t)
            # On the central part of the connection each term has positive action price.
            val.append(curvature*np.maximum(rate,0.)/(2*(self.k*1024)**2))
        return np.stack(val,axis=2)

def solve(C,w,steps,penalty=.003,linear=False):
    v=C.base[C.ids].ravel().copy()
    C.adjust(v)
    n=len(v);a=len(C.ii);m=4*a
    def quantities(x):
        cur=C.signed(x)/w[None,:,None]
        act=cur[C.ii].ravel()
        margins=C.constraints(x)
        tail=cur.copy();tail[C.ii]=0.
        t=np.sum(np.maximum(0.,tail)+penalty*np.abs(tail),axis=(0,2))
        return act,margins,t
    def price(x):
        f,g,t=quantities(x)
        return t+(np.maximum(0.,f)+penalty*abs(f)).reshape(a,2,2).sum(axis=(0,2))
    initial=price(v);print('initial objective',initial,'physical cost',initial*w,flush=True)
    ci=quantities(v)[1];ne=6*a
    target=np.minimum(np.maximum(.1*ci,2e-7),4e-5)
    target[ne*2:]=np.minimum(np.maximum(.15*ci[ne*2:],.0005),.025)
    trust=.025
    # y_k >= h_k and y_k >= 0, so (1+2p)y_k - p*h_k bounds the regularized cost.
    groups=np.arange(m).reshape(a,2,2)
    S=np.zeros((2,m))
    for j in [0,1]:S[j,groups[:,j].ravel()]=1.
    for it in range(steps):
        h,g,tail=quantities(v);H=np.zeros((m,n));G=np.zeros((len(g),n));eps=6e-7
        for k in range(2):
            for parity in range(2):
                t=np.arange(parity,len(C.ids),2);cols=2*t+k
                vp=v.copy();vm=v.copy();vp[cols]+=eps;vm[cols]-=eps
                hp,gp,_=quantities(vp);hm,gm,_=quantities(vm)
                dh=(hp-hm)/(2*eps);dg=(gp-gm)/(2*eps)
                for c,b in zip(cols,t):
                    pos=C.ids[b]-C.ii[0];r=np.arange((pos-1)*4,(pos+1)*4);H[r,c]=dh[r]
                    q=np.arange(6*(pos-1),6*(pos+1))
                    q=np.r_[q,q+ne,b+2*ne];G[q,c]=dg[q]
        A=np.block([[H,-np.eye(m),np.zeros((m,1))],
                    [-G,np.zeros((len(g),m+1))],
                    [-penalty*S@H,(1+2*penalty)*S,-np.ones((2,1))]])
        rhs=np.r_[-h,g-target,-tail+penalty*S@h]
        obj=np.r_[-.04*penalty*np.sum(H,axis=0),np.full(m,.04*(1+2*penalty)),1.]
        if linear:obj=np.r_[-penalty*np.sum(H,axis=0),np.full(m,1+2*penalty),0.]
        limits=[(max(-trust,1e-8-z),min(trust,np.pi-1e-8-z)) for z in v]+[(0.,None)]*(m+1)
        opt=linprog(obj,A_ub=A,b_ub=rhs,bounds=limits,method='highs',options={'threads':1,'primal_feasibility_tolerance':1e-10,'dual_feasibility_tolerance':1e-10})
        if not opt.success:
            print('LP adjustment',opt.message,flush=True)
            target=np.minimum(target,np.maximum(0.,g)*.65)
            trust=max(.003,trust*.7)
            if it>15: break
            continue
        p=opt.x[:n];old=price(v);merit=sum(old) if linear else old.max()+.04*sum(old);best=None
        for alpha in [1.,.70,.4,.22,.115,.05,.021,.009,.003]:
            x=v+alpha*p
            if np.min(C.constraints(x)-target)<-1.2e-7:continue
            cc=price(x);f=sum(cc) if linear else cc.max()+.04*sum(cc)
            if f<merit-1e-11 and (best is None or f<best[0]):best=f,x,alpha
        if best:
            _,v,alpha=best
            if alpha>.65:trust=min(.12,1.18*trust)
            if alpha<.075:trust*=.76
        else:trust*=.49
        if it%14==13 or trust<1e-6:
            C.adjust(v);g=C.constraints(v);target=np.minimum(target,np.maximum(1.2e-8,.74*g))
            print('round',it,'action costs',price(v)*w,'angular min',g.min(),'trust',trust,flush=True)
        if trust<1e-7:break
    v=restore(C,v)
    print('final',price(v)*w,'margin',C.constraints(v).min(),flush=True)
    return v

def restore(C,v):
    # Force positive slopes again on the actual secants after the last surrogate step.
    n=len(v)
    for it in range(10):
        C.adjust(v);g=C.constraints(v)
        m=2*6*len(C.ii)
        target=np.r_[np.full(m,4.0e-7), np.full(len(g)-m,.0001)]
        # The two end rectangles have fixed directions. Only inequalities incident
        # to a moving face can be corrected.
        J=np.empty((len(g),n));eps=5e-7
        for k in range(n):
            z=v.copy();z[k]+=eps;t=v.copy();t[k]-=eps
            J[:,k]=(C.constraints(z)-C.constraints(t))/(2*eps)
        active=np.max(np.abs(J),axis=1)>1e-8
        if np.min((g-target)[active])>=-2e-9:break
        lim=[(max(-.015,1e-10-a),min(.015,np.pi-1e-10-a)) for a in v]+[(0.,.015)]
        mat=np.block([[-J[active],np.zeros((sum(active),1))],[np.eye(n),-np.ones((n,1))],[-np.eye(n),-np.ones((n,1))]])
        rhs=np.r_[g[active]-target[active],np.zeros(2*n)]
        sol=linprog(np.r_[np.zeros(n),1.],A_ub=mat,b_ub=rhs,bounds=lim,method='highs',
                    options={'threads':1,'primal_feasibility_tolerance':1e-10})
        if not sol.success:print('angular correction',sol.message,flush=True);break
        v+=sol.x[:n]
    C.adjust(v)
    print('restored secant margin',C.constraints(v).min(),flush=True)
    return v

if __name__=='__main__':
    warnings.filterwarnings('ignore',category=OptimizeWarning)
    p=argparse.ArgumentParser()
    for k in ['geometry','datum','pre','out']:p.add_argument(k)
    p.add_argument('--weights',nargs=4,type=float,required=True);p.add_argument('--steps',type=int,default=180);p.add_argument('--radius',type=int,default=19);p.add_argument('--penalty',type=float,default=.003)
    a=p.parse_args();g,d,pre=[pickle.load(open(f,'rb')) for f in [a.geometry,a.datum,a.pre]]
    for j in [0,1]:
        C=Prices(g,d,pre,j,a.radius,256);v=solve(C,np.array(a.weights[2*j:2*j+2]),a.steps,a.penalty);C.assign(v,pre,j);pickle.dump(pre,open(a.out,'wb'))
