"""Verified Laurent substitution on the real radial segment."""
from flint import fmpz_poly as Z, arb_poly as P, arb as R
from templates import substitute as sub,check,cheb_norm,primitive,ctx


def lift(row,degree=None):
    n=len(row)-1 if degree is None else degree
    check(n>=len(row)-1,'Laurent support')
    return P([(row[abs(k)]/(2 if k else 1) if abs(k)<len(row) else 0)
              for k in range(-n,n+1)])


def collapse(p,n):
    return [p[n]]+[p[n-j]+p[n+j] for j in range(1,n+1)]


def fixed(v,unit):
    return int((v*unit).mid().floor().unique_fmpz())


def mul_series(a,b,n):
    c=[P([]) for j in range(n)]
    for i,v in enumerate(a):
        for j,w in enumerate(b[:n-i]):
            c[i+j]+=v*w
    return c


def laurent_compose(X,G,degree=400,bits=236):
    """Enclose G(X) as a bivariate series. X is already in [-1,1]."""
    n=len(X)
    unit=1<<bits
    span=max(len(c)-1 for c in X)
    check(span<degree,'radial margin')
    arg=[]
    xe=[]
    bound=[]
    for row in X:
        a=lift(row,span)
        b=Z([fixed(v,unit) for v in a])
        arg.append(b)
        xe.append(cheb_norm(a-P(b)*(R(1)/unit)))
        bound.append(cheb_norm(row))
    size=max(len(row) for row in G)
    target=[[fixed(v,unit) for v in row] for row in G]
    # Quantization applies separately at each power of the parameter.
    # Even on [-1,1], individual Taylor coefficients of T_i can exceed 1.
    error=[[abs(a-R(b)/unit) for a,b in zip(row,integers,strict=True)]
           for row,integers in zip(G,target,strict=True)]
    err=[R(0)]*n
    total=[Z([]) for _ in range(n)]
    old=[Z([]) for _ in range(n)]
    T=[Z([unit]).left_shift(degree)]+old[1:]
    delta=[R(0)]*n
    growth=[R(0)]*n
    for i in range(size):
        norms=[R(sum(abs(a) for a in row))/unit for row in T]
        for k,row in enumerate(target):
            if i<len(row):
                for j in range(n-k):
                    if row[i]:
                        total[j+k]+=T[j]*row[i]
                    err[j+k]+=error[k][i]*norms[j]+abs(G[k][i])*delta[j]
        if i==size-1:
            break
        if i==0:
            T,old=[b.left_shift(degree-span) for b in arg],T
            delta=list(xe)
            growth=list(xe)
            continue
        next_rows=[]
        for j in range(n):
            product=sum((arg[k]*T[j-k] for k in range(j+1)),Z([]))
            tail=sum(abs(a) for a in product.truncate(span))+sum(abs(a) for a in product.right_shift(span+2*degree+1))
            part=product.right_shift(span).truncate(2*degree+1)
            next_rows.append((part//(unit//2))-old[j])
            # U_{i-j} resolvent of the leading Chebyshev recurrence.
            local=2*R(tail)/unit**2+R(2*degree+1)/unit
            local+=2*sum(xe[k]*norms[j-k] for k in range(j+1))
            local+=2*sum(bound[k]*delta[j-k] for k in range(1,j+1))
            growth[j]=(growth[j]+local).upper()
        delta=[(e+d).upper() for e,d in zip(delta,growth,strict=True)]
        T,old=next_rows,T
    return [P(z)*(R(1)/unit**2) for z in total],err


def numerator(l,m,G,X,E,degree=400,bits=236):
    n=len(X)
    size=1+max(max(len(row) for row in l),max(len(row) for row in m))
    L=[lift(r,size) for r in l[:n]]
    M=[lift(r,2*size+degree) for r in m[:n]]
    LL=mul_series(L,L,n)
    w,error=laurent_compose(X,G,degree,bits)
    first=mul_series(M,[P([v]) for v in E],n)
    second=mul_series(LL,w,n)
    out=[collapse(a+b,2*size+degree) for a,b in zip(first,second,strict=True)]
    norm=[cheb_norm(row) for row in LL]
    fees=[sum(norm[k]*error[j-k] for k in range(j+1)) for j in range(n)]
    return out,fees


def disk(L,M,clock,G,T,d):
    """Take a disk in phase (cuts) or in scaled amplitude (predecessors)."""
    n=max(len(L),len(M))+len(clock)*max(len(L[0]),len(M[0]))
    l=sub(L,clock,n)
    m=sub(M,clock,n)
    Y=[primitive(a) for a in l]
    E=[sum(a) for a in Y]
    e0=E[0]
    drift=sum(abs(x)*d**j for j,x in enumerate(E) if j)
    check(e0>drift and d>1,'disk')
    # Compare y(s)/E(s) to y(0)/E(0) before taking norms.
    b=R(0)
    for j,y in enumerate(Y[1:],1):
        q=[u*e0-v*E[j] for u,v in zip(y,Y[0],strict=True)]
        b+=cheb_norm(q)*d**j
    b=b/(e0*(e0-drift))
    rho=1+2*b+2*(b*(1+b)).sqrt()
    ga=sum(d**i*sum(abs(v)*rho**j for j,v in enumerate(row)) for i,row in enumerate(G))
    ll=sum(d**i*cheb_norm(row) for i,row in enumerate(l))
    mm=sum(d**i*cheb_norm(row) for i,row in enumerate(m))
    num=(e0+drift)*mm+ll**2*ga
    ss=abs(clock[0]-T-e0.log())+sum(abs(x)*d**j for j,x in enumerate(clock) if j)-(1-drift/e0).log()
    return num.upper(),ss.upper(),b.upper()
