"""Root and weight containment for both Gauss-Legendre rules using Python integers."""
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
import json
import argparse
import flint


def need(ok, *args):
    if not ok:
        raise ArithmeticError(*args)


def dyadic(x):
    need(x.is_exact(), "not an exact component")
    m,e = map(int,x.man_exp())
    return Q(m << max(e,0),1 << max(-e,0))


def ball(a):
    need(a.is_finite(), "nonfinite ball")
    m,r = dyadic(a.mid()),dyadic(a.rad())
    need(r>=0, "negative radius")
    return m-r,m+r


def legendre(n,x,bits):
    """Approximate P_(n-1), P_n at an exact dyadic, with one absolute error bound."""
    need(abs(x)<=1 and x.denominator.bit_count()==1, "not a dyadic in [-1,1]")
    e = x.denominator.bit_length()-1
    s = 1 << (bits+2*n+96)
    a,b = s,int(s*x)
    need(Q(b,s)==x, "initial precision")
    for k in range(2,n+1):
        a,b = b, ((2*k-1)*x.numerator*b-(((k-1)*a)<<e))//(k<<e)
    # Error in lattice units <= 2 E_(k-1)+E_(k-2)+1 <= 3^k.
    return Q(a,s), Q(b,s), Q(3**n,s)


def verify(n,x,w,bits):
    left,right = x
    m,r = (left+right)/2,(right-left)/2
    u,v,err = legendre(n,m,bits)
    # P'_n = n (P_(n-1) - x P_n) / (1-x^2).
    der = n*(u-m*v)/(1-m*m)
    pad = n*(1+abs(m))*err/(1-m*m) + n**4*r
    need(abs(der)>pad,"derivative sign")
    newton = [m-a/b for a in (v-err,v+err) for b in (der-pad,der+pad)]
    lo,hi = min(newton),max(newton)
    need(left<lo<=hi<right, "root outside",n)
    # Recenter only the independent bound for P_(n-1). Round the new
    # midpoint to a dyadic, explicitly including the displacement.
    scale = 1 << (bits+72)
    y = Q(((lo+hi)*scale)//2,scale)
    a,_,error = legendre(n,y,bits)
    z = max(abs(y-lo),abs(y-hi))
    loss = error+n*n*z
    need(abs(a)>loss, "denominator")
    near,far = max(0,-hi,lo),max(-lo,hi)
    wl = 2*(1-far**2)/(n*(abs(a)+loss))**2
    wh = 2*(1-near**2)/(n*(abs(a)-loss))**2
    need(0<w[0]<=wl<=wh<=w[1],"weight outside",n)


def certify(n,bits):
    digest = sha256()
    previous = Q(1)
    with flint.ctx.workprec(bits):
        for k in range(n):
            # Only the test subject uses FLINT. Extract once. Everything
            # after this point is exact rational/integer arithmetic.
            x,w = map(ball,flint.arb.legendre_p_root(n,k,weight=True))
            need(-1<x[0]<=x[1]<previous,"order",n,k)
            previous = x[0]
            verify(n,x,w,bits)
            digest.update((str([str(t) for t in x+w])+'\n').encode())
    return dict(degree=n,bits=bits,isolated_nodes=n,verified_weights=n,balls_sha256=digest.hexdigest())


if __name__=='__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--out',type=Path)
    args = p.parse_args()
    results = [certify(640,320),certify(520,384)]
    data = dict(status='PASS_SCOPED',rules=results,flint=flint.__FLINT_VERSION__,
                python_flint=flint.__version__,script_sha256=sha256(Path(__file__).read_bytes()).hexdigest())
    report = json.dumps(data,indent=2,sort_keys=True)+'\n'
    print(report,end='')
    if args.out:
        args.out.write_text(report)
