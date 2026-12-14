"""Interval proof for the coefficient of the physical scalar jump. See response_bound.md."""
from wall import wall, seed_at_zero, tr, sp, y, c, s
from flint import arb, arb_mat, ctx
from functools import lru_cache


def mat(m,n,f):
    return arb_mat(m,n,[f(i,j) for i in range(m) for j in range(n)])


def block(A,i,n,j,m):
    return mat(n,m,lambda k,l:A[i+k,j+l])


def hcat(A,B):
    k=A.ncols()
    return mat(A.nrows(),k+B.ncols(),lambda i,j:A[i,j] if j<k else B[i,j-k])


def boxes(A,r):
    return arb_mat(A.nrows(), A.ncols(), [a+arb(0,r) for a in A.entries()])


def frame(A,roots):
    """Columns in negative and nonnegative eigenspaces of A, respectively."""
    I=tr.ball(tr.eye)
    U=arb_mat(18,0)
    for p,m in zip([-1-v for v in roots]+roots, [1,2,2,1,2,1]*2):
        proj=I
        for a in roots:
            for q in (a,-1-a):
                if not (p-q).contains(0):
                    proj=(A-q*I)*proj/(p-q)
        for _ in range(m):
            # Choosing a well-scaled column needs no exact argmax.
            k=max(range(18),key=lambda j:float(sum(proj[i,j]*proj[i,j] for i in range(18))))
            b=tr.select(proj,[k])
            b=b/(b.transpose()*b)[0,0].sqrt()
            U=hcat(U,b)
            proj=proj-b*(b.transpose()*proj)
    return U,U.inv()


def down(blocks,a,z,h):
    """From t=a to t=a(1-h) for 0<=h<=1/2, via a convergent Taylor expansion."""
    H0,H1,H2=blocks
    I=tr.ball(tr.eye)
    D=H0+a*H1+a*a*H2
    E=a*H1+2*a*a*H2
    F=a*a*H2
    assert 0<a<=arb(1)/2 and 0<=h<=arb(1)/2
    v=z
    w=r=arb_mat(18,z.ncols())
    total=v
    # Weighted coefficients already include h^j.
    for j in range(270):
        v,w,r=(((j*(1-2*a)*I-D)*v + h*((j-1)*a*I+E)*w-h*h*F*r)
               * (h/((1-a)*(j+1)))),v,w
        total+=v
    radius=9*max(map(tr.entrynorm,(v,w,r)))
    return boxes(total,radius)


def inner_series(H):
    I=tr.ball(tr.eye)
    A,B,C=H
    coeffs=[tr.ball(seed_at_zero())]
    prev=arb_mat(18,1)
    for j in range(1,25):
        old=coeffs[-1]
        coeffs.append((j*I-A).solve(((j-1)*I+B)*old+C*prev))
        prev=old
    return coeffs


def horner(polynomial,t):
    v=polynomial[-1]
    for u in polynomial[-2::-1]:
        v=t*v+u
    return v


def inner(series,t):
    # Tail for all 0 <= t <= 1/64. Recurrence contracts by 1/8 from j=25.
    tail=max(tr.entrynorm(series[j])*arb(64)**(-j) for j in (23,24))
    return boxes(horner(series,t),tail*2/7)


@lru_cache(maxsize=1)
def wall_data():
    # Use one common polynomial denominator per row, normalized at zero.
    numer=[]
    denom=[]
    for i in range(11):
        row=wall().row(i)
        den=sp.polys.polytools.lcm_list([sp.denom(v) for v in row],y)
        den=sp.cancel(den/den.subs(y,0))
        denom.append(sp.Poly(den,y))
        numer.append([sp.Poly(sp.cancel(den*q),y) for q in row])
    assert max(poly.degree() for row in numer for poly in row)<=4
    assert max(poly.degree() for poly in denom)<=4
    def coefficients(A):
        return [mat(11,len(A[0]),lambda i,j:tr.real(A[i][j].nth(k))) for k in range(5)]
    return coefficients(numer),coefficients([[q] for q in denom])


def enclose(P,error):
    # For the centered iteration dx = error + P dx
    u=boxes(error,tr.entrynorm(error)/256)
    for _ in range(25):
        v=error+P*u
        if all(x.contains_interior(z) for x,z in zip(u.entries(),v.entries())):
            return u
        if tr.entrynorm(v)>1.e6:
            break
        u=mat(v.nrows(),1,lambda i,j: v[i,j]+arb(0,v[i,j].rad()/256+arb('1e-45')))
    raise ArithmeticError("Krawczyk radius")


def evaluate(K,inside,t):
    r=tr.real(c)*t/(1-t)
    numer,denom=wall_data()
    # Only the final row needs rescaling. All other equations have RHS zero
    # when written on the full jump.
    D=horner(denom,r)
    assert all(q>0 for q in D.entries())
    W=horner(numer,r)
    B=block(W,0,11,0,18)
    J=hcat(B*K,block(W,0,11,18,1))
    v=B*inside
    top=block(J,0,10,0,10)
    rhs=block(v,0,10,0,1)
    bottom=block(J,10,1,0,10)
    R=top.mid().inv()
    # Fixed point preconditioning with an interval residual.
    approx=R*rhs.mid()
    P=tr.ball(sp.eye(10))-R*top
    error=R*(rhs-top*approx)
    correction=enclose(P,error)
    val=(bottom*(approx+correction))[0,0]-v[10,0]
    return val*(2*((tr.real(c)+r)/(tr.real(s)+r)).sqrt()/105)/D[10,0]


def bound(U,G,inside,t):
    r=tr.real(c)*t/(1-t)
    W,D=wall_data()
    multiplier=2*((tr.real(c)+r)/(tr.real(s)+r)).sqrt()/105
    # Last column -1 introduces the unknown scaled scalar response in the solve.
    last=mat(11,1,lambda i,j:-int(i==10))
    den=horner(D,r)
    assert all(q>0 for q in den.entries())
    W0=horner(W,r.mid())
    L0=hcat(block(W0,0,11,0,18)*chart(U,G.mid()),block(W0,0,11,18,1))
    R=hcat(L0,last).mid().inv()
    data=[R*q for q in W]
    C=[block(q,0,11,0,18)*U for q in data]
    C=horner(C,r)
    L1=hcat(block(C,0,11,0,9)+block(C,0,11,9,9)*G,
            block(horner(data,r),0,11,18,1))
    P=tr.ball(sp.eye(11))-hcat(L1,R*last)
    target=block(horner(data,r),0,11,0,18)*inside
    answer=enclose(P,target)
    return answer[10,0]*multiplier/den[10,0]


def start():
    H,O=tr.system()
    roots,_=tr.hroots(H[0])
    basis=tr.outer(O)
    H=list(map(tr.ball,H))
    O=list(map(tr.ball,O))
    tr.check_norms(H)
    z=tr.continuation(O,1,arb(0),basis,N=410)
    U,V=frame(H[0],roots)
    a=arb(1)/2
    for _ in range(5):
        z=down(H,a,z,arb(1)/2)
        a/=2
    assert a==arb(1)/64
    return H,z,inner_series(H),U,V,roots


def graph(V,z):
    p=V*z
    return block(p,9,9,0,9)*block(p,0,9,0,9).inv()


def chart(U,G):
    return block(U,0,18,0,9)+block(U,0,18,9,9)*G


def compare(H,U,V,G,roots,a):
    """Bootstrap a graph bound over the entire tail 0<t<=a."""
    t=a.union(arb(0))
    Z=V*(H[0]+H[1]+t*H[2])*U/(1-t)
    A,B,C,D=[block(Z,i,9,j,9) for i in (0,9) for j in (0,9)]
    rr=[r for r,m in zip(roots,[1,2,2,1,2,1]) for _ in range(m)]
    T=G
    for k in range(25):
        F=(C+D*T)-T*(A+B*T)
        out=mat(9,9,lambda i,j:G[i,j].union(-t*F[i,j]/(1+rr[i]+rr[j])))
        if all(a0.contains_interior(a1) for a0,a1 in zip(T.entries(),out.entries())):
            return T
        T=mat(9,9,lambda i,j:out[i,j]+arb(0,(out[i,j].rad()+arb('1e-20'))/64))
    raise ArithmeticError('No invariant graph enclosure')


def main():
    ctx.prec=512
    H,z,series,U,V,roots=start()
    a=arb(1)/64
    limit=evaluate(block(U,0,18,0,9),series[0],arb(0))
    assert limit>arb('-0.095270719856657') and limit<arb('-0.095270719856655')
    print('Deep wall limit',limit.str(20))
    T=compare(H,U,V,graph(V,z),roots,a)
    assert tr.entrynorm(T)<arb('.0043')
    lo,hi=arb(0),arb(-1)
    for j in range(64):
        t=(j*a/64).union((j+1)*a/64)
        val=bound(U,T,inner(series,t),t)
        assert arb('-.098')<val<arb('-.081')
        lo=min(lo,val.lower())
        hi=max(hi,val.upper())
    print('PASS  all 0 < t <= 1/64, bounds',lo.str(10),hi.str(10))
    for depth in ['3','4','5','6','6.75','7','7.2','8','9']:
        q=(-arb(depth)).exp()
        t=tr.real(s)*q/(tr.real(s)*q+tr.real(c)*(1-q))
        while t<a/2:
            z=down(H,a,z,arb(1)/2)
            a/=2
        p=down(H,a,z,1-t/a)
        val=evaluate(p,inner(series,t),t)
        assert val.rad()<arb('1e-13') and arb('-.098')<val<arb('-.081')
        print('D =',depth,'   jump per tau',val.str(15))


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    main()
