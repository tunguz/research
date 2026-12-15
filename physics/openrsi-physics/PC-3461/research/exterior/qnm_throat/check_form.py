from pathlib import Path
import sys
import numpy as np
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent.parent/'spectrum'))
import backgrounds as bg, weyl

def get(tau):
    if not tau:return bg.kerr(7/26)
    folder=HERE.parent/('outward' if tau>0 else 'qnm_ingoing')
    return bg.load(f'new_{tau}',folder/f'new_{tau}.json')

S=[0,1,1,2,2]


def coefficients(x,g,p,b,gp,pp,bp,gpp,k,root):
    # T_s=sqrt(1-x^2) d/dx+s x/sqrt(1-x^2)
    # quadratic form sum B T^2 + 2 W (T_s u) v + M uv
    t=root(3)
    d=1-x*x
    v=root(b/g)
    dv=v*(bp/b-gp/g)/2
    f=root(k)/(2*g*p)
    w=-v*gp/g
    dw=-dv*gp/g-v*(gpp/g-(gp/g)**2)
    l=v*pp/(2*p)
    m=dv-l
    D=g*v*w
    dD=gp*v*w+g*dv*w+g*v*dw
    X=-root(p)*v/2
    Y=f*g*v
    rx=dv/v+pp/(2*p)
    ry=dv/v-pp/p
    R0=d*w*w/2-v*(d*dw-x*w)-1
    R1=p/(2*g*g)-d*l*w-1
    R2=-(d*m-x*v)*w-1
    common=6-4*p/g+2*g+g*(R0+R1+R2)+6*f*f*g+g*d*w*w -d*dD+2*x*D
    E=b+x*bp
    q=g*d*l*(l+w)
    H=g*d*m*(m+w)-x*g*v*(2*m+w)
    diag=[
        common+g*(R0+4*R1+R2)+3*q,
        common+3*g*(R0+R1)+4*q+H+E,
        common+3*g*(R1+R2)+q+H+E,
        common+3*g*(R0+R2)+q+4*H+2*E,
        common+3*g*(R0+R2)+q+4*H+2*E,
    ]
    A={(0,1):-t*X,(0,2):-t*Y,(1,3):-X,(1,4):-Y,(2,3):Y,(2,4):-X}
    W={key:2*val for key,val in A.items()}
    M={}
    for (i,j),val in A.items():
        ratio,deriv=(m/v,rx) if (i,j) in [(0,1),(1,3),(2,4)] else (dv/v,ry)
        M[i,j]=val*(deriv-(2*S[i]+1)*ratio)
    M[0,3]=t*g*(v*dw-w*w/2-m*w-l*(l+w))
    return b,W,M,diag


def ev(B,x):
    g,p,b=[B[key] for key in ('G','P','B')]
    return coefficients(x,g(x),p(x),b(x),g.deriv()(x),p.deriv()(x),b.deriv()(x),
                        g.deriv(2)(x),B['K'],np.sqrt)


def verify(tau,N=10):
    B=get(tau)
    x,weights=np.polynomial.legendre.leggauss(64)
    d=1-x*x
    u,du=weyl.trial(x,N)
    br=np.array([v[2] for v in weyl.channels(2)][-5:])
    H=weyl.assemble(B,N)
    u=np.einsum('piab,cab->pci',u,br)
    du=np.einsum('piab,cab->pci',du,br)
    T=np.sqrt(d)[:,None,None]*du+u*np.array(S)[None,:,None]*(x/np.sqrt(d))[:,None,None]
    b,W,M,diag=ev(B,x)
    def mul(y,v,p):
        return np.einsum('n,ni,nj->ij',p*weights,y,v)
    D=sum(mul(T[:,i],T[:,i],b)+mul(u[:,i],u[:,i],diag[i]) for i in range(5))
    D+=sum(mul(T[:,i],u[:,j],val)*2 for (i,j),val in W.items())
    D+=sum(mul(u[:,i],u[:,j],val*d**((S[j]-S[i])/2))*2 for (i,j),val in M.items())
    print('defect',np.max(abs((D+D.T)/2-H)))
    bc,Wc,Mc,dc=ev(get(0),x)
    print('coefs',np.max(abs(b-bc)),np.sqrt(sum(max(abs(v-Wc[k]))**2 for k,v in W.items())),np.sqrt(2*sum(max(abs(v-Mc[k]))**2 for k,v in M.items())+sum(max(abs(v-u))**2 for v,u in zip(diag,dc))))


if __name__=='__main__':
 for tau in [0,.1,-.1,.25]:verify(tau)
