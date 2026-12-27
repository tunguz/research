"""Exact composition defects and homogeneous residual coefficients."""
from jets import BITS,S,up,mass,check,convolution
import subprocess


def kernel(z,G,N,path,bits=BITS):
    K=len(z)
    n=len(G)
    f=len(G[0])
    check(all(len(row)==len(z[0]) for row in z) and all(len(row)==f for row in G),
          'rectangular coefficients')
    rows=[[K,N,len(z[0])-1,n,f,bits],*z,*G]
    msg='\n'.join(' '.join(map(str,row)) for row in rows)+'\n'
    ret=subprocess.run([str(path)],input=msg,text=True,stdout=subprocess.PIPE,check=True)
    out=[list(map(int,line.split())) for line in ret.stdout.splitlines()]
    check(len(out)==n-1+K+f-1,'kernel output')
    costs=out[:n-1]
    q=out[n-1:]
    check(all(len(row)==N+1 for row in q),'radial dimension')
    check(all(len(r)==3 and min(r)>=0 for r in costs),'recurrence charges')
    return q,costs


def composition(jet,N,path):
    z,G=jet['z'],jet['G']
    q,costs=kernel(z,G,N,path)
    fees=[0,0]
    for i,f in enumerate(jet['zr']):
        # d_j bounds forcing at order j in units 1/S². Convolution
        # against j+1 gives the full propagated error at each mode.
        slope=cur=f*S
        for j,(p,loss,tail) in enumerate(costs,1):
            fees[i]+=cur*mass(G[j])
            slope+=(tail if i else loss)+2*p*f
            cur+=slope
    fees[0]+=jet['ge']*S*S
    return q,fees


def packed(a,w):
    row=[*a[:0:-1],2*a[0],*a[1:]]
    bias=1 << (8*w-1)
    d=b''.join((x+bias).to_bytes(w,'little') for x in row)
    return (int.from_bytes(d,'little')-
            int.from_bytes(bias.to_bytes(w,'little')*len(row),'little'))


def radial_product(a,b):
    """Chebyshev product returning twice the exact coefficients."""
    w=(8*(mass(a)+1)*(mass(b)+1)).bit_length()//8+1
    u=packed(a,w)*packed(b,w)
    n=len(a)+len(b)-1
    bias=1 << (8*w-1)
    tmp=u+int.from_bytes(bias.to_bytes(w,'little')*(2*n-1),'little')
    raw=tmp.to_bytes(w*(2*n-1),'little')
    v=[int.from_bytes(raw[i:i+w],'little')-bias for i in range((n-1)*w,len(raw),w)]
    check(v[0]%2==0,'middle coefficient')
    v[0]//=2
    return v


def product(p,q,K):
    """First K rows of 2 p q."""
    r=[[0]*(len(p[0])+len(q[0])-1) for _ in range(K)]
    for i,a in enumerate(p[:K]):
        if not any(a):
            continue
        for j,b in enumerate(q[:K-i]):
            if any(b):
                v=radial_product(a,b)
                r[i+j]=[x+y for x,y in zip(r[i+j],v,strict=True)]
    return r


def residual(jet,q,fees):
    L,M,E,G=(jet[k] for k in ('L','M','E','G'))
    le,me,ee,ge=(jet[k] for k in ('le','me','ee','ge'))
    K=len(jet['z'])
    mL,mM,mG=(sum(map(mass,p)) for p in (L,M,G))
    defect=(ee*(mM+me)+me*mass(E))*S**3+le*(2*mL+le)*(mG+ge)*S**2
    err=defect+mL*mL*fees[0]
    # q is in units S^-2, hence H units 1/(4*S^4).
    flow=product(product(L,L,K),q,K)
    for i,row in enumerate(M[:K]):
        for j,v in enumerate(E[:K-i]):
            for k,x in enumerate(row):
                flow[i+j][k]+=4*S*S*v*x
    l=list(map(mass,L))
    tail=mL*mL*fees[1]
    tail+=sum(convolution(list(map(mass,M)),list(map(abs,E)))[K:])*S**3
    tail+=sum(convolution(convolution(l,l),list(map(mass,q)))[K:])*S
    return flow,[up(err,S**4),up(tail,S**4)]
