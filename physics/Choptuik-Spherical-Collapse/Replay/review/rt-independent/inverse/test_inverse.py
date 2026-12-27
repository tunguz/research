"""Direct triangular elimination on raw unweighted inputs and integer crosschecks."""
from pathlib import Path
from fractions import Fraction as Q
from itertools import product
import pytest
import matrix as m
import check as checker
import numpy as np

def coefficients(u,sector,r,sharp):
    a,b,c,d,e,f,g=u
    if sharp:
        return [[b-d,-a/2-e,b+d],[a/2-c,2*b-c-a/2,2*b-c-a/2]][r][sector]
    return [[b-d,a-2*e,0,-a,-2*b,2*g,2*f],
            [a/2-c,4*b,-a-2*c,0,0,0,0],
            [c-a/2,-2*b,a,0,0,2*f,-2*g],
            [0,2*f,-2*g,0,0,2*b,-2*c]][r][sector]

def kernel(v,f,k,sec,d,sharp,imag):
    if abs(f)>40 or abs(k)>100:return Q(0)
    a=[Q(r[abs(f)][abs(k)][imag],1<<70)*(-1 if imag and f<0 else 1) for r in v]
    i=abs(k)%2
    u=[a[0]]+sum([[x*(1-i),x*i] for x in a[1:]],[])
    return coefficients(u,sec,d,sharp)

def line(v,inp,f,d,sharp):
    # Explicitly distribute conjugate signs and radial copies. Use
    # (D+mu) directly, without the difference equation in matrix.cpp.
    field,a,b,im=inp
    sec=0 if not field else 2*field-1+b%2
    gamma={(0,1):1} if sharp else {(0,1):1,(0,2):-1,(2,1):2,(6,3):2}
    suffix=[Q(0),Q(0)]
    for k in range(b+100,-1,-1):
        if d==0 and k%2==0:continue
        p,q=Q(0),Q(0)
        for i,j in product({a,-a},{b,-b}):
            x,y=[kernel(v,f-i,k-j,sec,d,sharp,h)for h in range(2)]
            if im:
                x,y=(-y,x) if i>0 else (y,-x)
            p+=x
            q+=y
        if f==a and k<b and (b-k)%2:
            add=2*m.MU*gamma.get((sec,d),0)*(-1)**((b-k)//2)
            if im:q+=add
            else:p+=add
        p-=suffix[0]
        q-=suffix[1]
        D=m.MU*(k+1)
        B=Q(f,2)
        re=(D*p+B*q)/(D*D+B*B)
        ii=(D*q-B*p)/(D*D+B*B)
        suffix[0]+=2*m.MU*k*re
        suffix[1]+=2*m.MU*k*ii
        yield k,(re,ii)

def wt(f,k):
    return (1+(f>0))*(1+(k>0))*m.T**f*m.R**k

@pytest.mark.parametrize('sharp',[True,False])
def test_column_lines(tmp_path,sharp):
    H=(1,1)if sharp else (20,60,6,25)
    block,loss,rows=m.make(tmp_path,3,(6,10,H))
    table={key:k for k,key in enumerate(rows)}
    v=m.data()
    for i in range(len(block)):
        d,a,b,im=key=rows[i]
        if key==m.PARAM or b not in [0,1,8,9] or a>3:continue
        for u in range(len(H)):
            for f in [int(u==3),2+int(u==3),40+int(u==3)]:
                for k,z in line(v,key,f,u,sharp):
                    cost=Q(0)
                    for j in range(1+(f>0)):
                        e=u,f,k,j
                        exact=z[j]*wt(f,k)/wt(a,b)+int(key==e)
                        cost+=abs(exact-Q(int(block[i,table[e]]),m.DEN))
                    assert cost<=32*Q(int(loss[i])+4,m.S)/max(m.MU*(k+1),Q(f,2))

def test_parameter_transport(tmp_path):
    # A lone field 1 at n=1. Projection gives a diagonal first
    # entry and division forces radial constants of opposite signs.
    v=[[[[0,0] for j in range(101)] for k in range(41)]for f in range(4)]
    v[0][0][1][0]=1<<70
    rows,n,idx=m.layout(6,10,(20,60,6,25))
    result=np.zeros(len(rows),dtype=np.int64)
    m.parameter(v,idx,result)
    vals={k:Q(int(y),m.DEN)for k,y in zip(rows,result,strict=True) if y}
    assert len(vals)==3
    for f,j,c in [(0,1,1),(1,0,2),(2,0,-2)]:
        assert abs(vals[f,0,j,0]-c*wt(0,j)/m.MU)<=Q(1,2*m.DEN)

def test_integer_dot(tmp_path):
    rng=np.random.default_rng(121)
    n,r=15,73
    H=rng.integers(1,61,r,dtype=np.int32)
    a=rng.integers(-5*m.DEN,5*m.DEN,(n,r),dtype=np.int64)
    b=rng.integers(-100000,100000,(n,n),dtype=np.int32)
    e=rng.integers(1,10**9,n,dtype=np.int64)
    p=rng.integers(24,35,n,dtype=np.int32)
    ans=checker.dot(tmp_path,a,b,p,H,e,2,n)
    compressed=[[int(x+2**22)//2**23 for x in row]for row in a]
    for i in range(n):
        q=list(map(int,b[i]))
        norm=sum(map(abs,q))
        z=0;loss=0
        for j in range(r):
            y=sum(q[k]*compressed[k][j]for k in range(n))
            z+=abs(y-((2**(27+int(p[i]))) if i==j else 0))*int(H[j])
            loss+=sum(abs(q[k]*(int(a[k,j])-compressed[k][j]*2**23)) for k in range(n))*int(H[j])
        d=2**int(p[i])*int(H[i])
        x=[Q(z,(1<<27)*d),Q(loss,m.DEN*d),Q(sum(abs(v)*int(u)for v,u in zip(q,e)),m.DEN*d),
           Q(norm,d),Q(norm,2**int(p[i]))]
        assert list(ans[i,:5])==[-(-v*2**40//1)for v in x]

def test_fail_closed(tmp_path):
    z=np.full((2,2),2**30,dtype=np.int32)
    with pytest.raises(ArithmeticError):
        checker.dot(tmp_path,np.zeros((2,2),dtype=np.int64),z,np.array([20,20],dtype=np.int32),
                    np.array([1,1],dtype=np.int32),np.zeros(2,dtype=np.int64),1,2)

def full_controls(folder,tag):
    """Optional direct rational comparison on actual rectangular arrays."""
    M,N,H=m.SPECS[tag]
    rows,n,idx=m.layout(M,N,H)
    block=np.load(folder/'block.npy',mmap_mode='r')
    loss=np.load(folder/'loss.npy',mmap_mode='r')
    m.check(block.shape==(n,len(rows)) and loss.shape==(n,),'dimensions')
    v=m.data()
    columns=set()
    for d in range(len(H)):
        for b in ([1,N-1] if not d else [0,1,N-2,N-1]):
            for a in [int(d==3),M-2+int(d==3)]:
                for im in range(1+(a>0)):
                    i=int(idx[d,a,b])+im
                    if rows[i]!=m.PARAM:columns.add(i)
    count=lines=0
    for i in sorted(columns):
        d,a,b,im=key=rows[i]
        for u in range(len(H)):
            # Include the support edges, the diagonal and its closest neighbours.
            start=int(u==3)
            for f in sorted({k for k in range(start,M+40,2)
                             if abs(k-a) in (0,1,2,39,40) or k==start}):
                lines+=1
                for k,z in line(v,key,f,u,tag=='sharp'):
                    cost=Q(0)
                    for j in range(1+(f>0)):
                        e=u,f,k,j
                        exact=z[j]*wt(f,k)/wt(a,b)+int(key==e)
                        col=int(idx[u,f,k])+j
                        m.check(rows[col]==e,'layout')
                        cost+=abs(exact-Q(int(block[i,col]),m.DEN))
                    m.check(cost<=32*Q(int(loss[i])+4,m.S)/max(m.MU*(k+1),Q(f,2)),(key,u,f,k,cost))
                    count+=1
    print('PASS_DIRECT_LINES',tag,len(columns),lines,count,flush=True)

if __name__=='__main__':
    import sys,tempfile
    for tag in m.SPECS:
        if len(sys.argv)>1:full_controls(Path(sys.argv[1])/tag,tag)
        else:
            with tempfile.TemporaryDirectory() as tmp:
                m.write(Path(tmp),10,tag)
                full_controls(Path(tmp),tag)
