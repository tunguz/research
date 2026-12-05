"""Four neighboring trajectories on the stable and unstable manifolds of a connection."""
from geometry import *
from hom import invol
class Inverse:
    def __init__(self,P):self.P=P
    def __call__(self,z,jac=False):
        if jac:
            q,M=self.P(z*R,True)
            return q*R,R[:,None]*M*R
        return R*self.P(z*R)

def phase_curve(P,ref,f,u0,axis,amp):
    n=len(ref)-1
    # The initial guess displaces the entire half orbit along the tangent to its manifold.
    tang=[u0];gains=[]
    for z in ref[:-1]:
        v=P(z,True)[1]@tang[-1]
        h=length(v);tang.append(v/h);gains.append(h)
    scalar=[amp/(axis@tang[-1])]
    for h in reversed(gains):scalar.append(scalar[-1]/h)
    guess=np.array([z+u*v for z,u,v in zip(ref,tang,reversed(scalar))])
    mid=ref[-1]
    def plane(z):return axis@(z-mid)-amp,axis
    return correct_half(P,guess,f,u0,plane,its=6)

def diagdata(data,phase,offset=0.):
    E=data['E']; P=QMap(E);inv=Inverse(P); f,g=data['fixed']
    arc=data['arcs'][0];ref=np.array([a['c'] for a in arc])
    mid=len(arc)//2
    axis=normalize(arc[mid]['p']-arc[mid]['q'])
    scale=length(arc[mid]['p']-arc[mid]['q'])/2
    theta=abs(float(cross(arc[mid]['u'],arc[mid]['s'])))
    # Deep shooting endpoints ensure that the affine saddle boundary condition
    # contributes negligible error to the middle of the reference manifold.
    i0=next(i for i in range(mid) if length(ref[i]-f['c'])>mp.mpf('1e-13'))
    i1=next(i for i in reversed(range(mid,len(arc))) if length(ref[i]-g['c'])>mp.mpf('1e-13'))
    radius=max(1e-17,np.sqrt(theta)*1e-4)
    k0=next(i for i in range(mid) if length(ref[i]-f['c'])>radius)
    k1=next(i for i in reversed(range(mid,len(arc))) if length(ref[i]-g['c'])>radius)
    sides=[]
    for sign in (1,-1):
        amp=scale*(mp.mpf(str(offset))+sign*mp.mpf(str(phase)))
        ut=phase_curve(P,ref[i0:mid+1],f['c'],f['u'],axis,amp)
        st=phase_curve(inv,ref[mid:i1+1][::-1],g['c'],g['s'],axis,amp)
        gap=ut[-1]-st[-1]
        print('phase',phase,'sign',sign,'gap',fl(gap),'tangent mismatch',float(axis@gap),flush=True)
        up=list(ut[k0-i0:]);sp=list(st[i1-k1:])
        for i in range(mid,k1):up.append(P(up[-1]))
        for i in range(k0,mid):sp.append(inv(sp[-1]))
        sides.append([np.array(up),np.array(sp[::-1])])
    z=np.array(sides) # axes: sign, manifold, iterate, component
    w=np.empty_like(z)
    for si in range(2):
        for mi in range(2):
            for j,p in enumerate(z[1-si,1-mi,::-1]):
                w[si,mi,j]=invol(P,p)
    return dict(E=E,fixed=data['fixed'],arcs=[z,w],refs=[ref[k0:k1+1],np.array([invol(P,p) for p in reversed(ref[k0:k1+1])])],phase=phase)

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('energy');ap.add_argument('phase',type=float);ap.add_argument('--geo');ap.add_argument('--offset',type=float,default=0.);ap.add_argument('--out')
    a=ap.parse_args()
    path=a.geo or 'trials/geo'+a.energy+'.pkl'
    with open(path,'rb') as f:data=pickle.load(f)
    ans=diagdata(data,a.phase,a.offset)
    with open(a.out or f'trials/dia{a.energy}-{a.phase}.pkl','wb') as f:pickle.dump(ans,f)
