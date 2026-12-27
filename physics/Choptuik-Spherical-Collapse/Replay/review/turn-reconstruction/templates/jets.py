"""Time substitution, primitive, quoted clock and rational argument bounds."""
from fractions import Fraction as F
from raw import CAP, D, check

BITS=230
S=1 << BITS


def up(x,y=1):
    return -(-x//y)


def near(n,d):
    return (n+(d>>1))//d


def mass(p):
    return sum(map(abs,p))


def convolution(a,b):
    out=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                out[i+j]+=x*y
    return out


def powers(a,n,cap):
    """Integer matrix for t^i cap^i (500 a(t cap)-257)^j at grid S."""
    numer=[500*x for x in a]
    numer[0]-=257*D
    den=D*cap.denominator**(len(a)-1)
    z=[x*cap.numerator**j*cap.denominator**(len(a)-1-j)
       for j,x in enumerate(numer)]
    b,d=[1],1
    out=[]
    for j in range(n):
        out.append((b,d))
        b,d=convolution(b,z),d*den
    return out


def face(rows,prop,cap):
    width=max(len(row) for t in rows for row in t)
    y=[[0]*width for _ in range(len(prop[-1][0])+len(rows)-1)]
    err=0
    for i,t in enumerate(rows):
        for row,(z,d) in zip(t,prop,strict=True):
            nd=S*cap.numerator**i
            dd=d*cap.denominator**i
            err+=len(z)*mass(row)
            for j,x in enumerate(z):
                val=near(x*nd,dd)
                if val:
                    dest=y[i+j]
                    for r,p in enumerate(row):
                        dest[r]+=p*val
    err=up(err,D)
    for row in y:
        for r,x in enumerate(row):
            if x:
                row[r]=near(x,D)
                err+=1
    return y,err


def primitive(row):
    a=[2*row[0],*row[1:],0,0]
    b=[0]+[near(a[j-1]-a[j+1],4*j) for j in range(1,len(row)+1)]
    b[0]=-sum(b[2::2])+sum(b[1::2])
    return b


def weighted(row,cap):
    """Project exact wave coefficients into integer grid at t cap."""
    a=[]
    for j,p in enumerate(row):
        a.append([near(x*S*cap.numerator**j,D*cap.denominator**j) for x in p])
    n=max(map(len,a))
    return [[row[i] if i<len(row) else 0 for row in a] for i in range(n)],sum(map(len,a))


def clock(a,cap,E,ee,TC,K):
    # Input error paid by log-Lipschitz. Sum powers through K-1 exactly.
    check(len(a)<=K and len(E)>=K,'amplitude orders')
    dt=TC[0]*F(1,1<<320)
    e0=E[0]
    positive=e0-mass(E[1:])-ee
    check(positive>S*F('.298'),'mean floor')
    z=F(S-e0,S+e0)
    check(0<z<1,'atanh argument')
    # Round every positive Taylor term out to a common scale.
    n=161
    partial=sum((2*z**j*S)//j for j in range(1,2*n,2))
    fee=F(n,S)+2*z**(2*n+1)/((2*n+1)*(1-z*z))
    fee+=F(ee,positive)+F(TC[1],1<<320)
    out=[F(x,D)*cap**j for j,x in enumerate(a)]+[F(0)]*(K-len(a))
    out[0]+=F(partial,S)-dt
    p=[1]
    R=F(mass(E[1:]),e0)
    tail=R**K/(K*(1-R))
    omitted=0
    for k in range(1,K):
        p=convolution(p,[0]+E[1:])
        den=k*e0**k
        sign=(-1)**k
        for j,x in enumerate(p[:K]):
            out[j]+=F(sign*x,den)
        omitted=omitted*mass(E[1:])+mass(p[K:])
        tail+=F(omitted,den)
        p=p[:K]
    out=list(map(abs,out))
    out[0]+=fee
    return out+[tail]


def prepare_jet(key,data,TC,K):
    cap=CAP[key]
    a=data['a']
    p=powers(a,len(data['L'][0]),cap)
    L,le=face(data['L'],p,cap)
    M,me=face(data['M'],p,cap)
    G,ge=weighted(data['G'],cap)
    Y=list(map(primitive,L))
    ye=le+2*(len(Y[0])-1)*len(Y)
    E=list(map(sum,Y))
    ee=ye
    cl=clock(a,cap,E,ee,TC,K)
    ml=sum(map(mass,L))
    ll=2*L[0][0]-ml-le
    em=E[0]-mass(E[1:])-ee
    check(ll>0 and em>0,'map strictly increasing')
    z=[]
    for j,y in enumerate(Y[:K]):
        row=[2*x*S for x in y]
        row[0]-=E[j]*S
        for k in range(1,j+1):
            for i,x in enumerate(z[j-k]):
                row[i]-=E[k]*x
        z.append([near(x,E[0]) for x in row])
    width=len(z[0])
    residual=[[0]*width for _ in range(len(Y)+K-1)]
    for j,row in enumerate(Y):
        residual[j]=[2*x*S for x in row]
        residual[j][0]-=E[j]*S
    for i,w in enumerate(z):
        for j,v in enumerate(E):
            if v:
                for k,x in enumerate(w):
                    residual[i+j][k]-=v*x
    zr=[up(sum(map(mass,residual[:K]))+(2*ye+ee)*S+ee*sum(map(mass,z)),em),
        up(sum(map(mass,residual[K:])),em)]
    return dict(L=L,M=M,E=E,z=z,G=G,clock=cl,le=le,me=me,ee=ee,ge=ge,zr=zr,
                ll=ll,em=em)
