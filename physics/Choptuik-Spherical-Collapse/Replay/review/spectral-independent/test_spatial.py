"""Independent analytic and adversarial checks for spatial.py."""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
import spatial as s
from flint import arb, ctx
import pytest


def test_manufactured_n_one():
    # Identity chart, c=n=f=1, hence w=2, e=1/2, g=exp(y^2),
    # D=G(y^2-m), m=(G(1)-1)/2. At the cone B(1)=0, U(1)=D(1).
    with ctx.workprec(320):
        one,zero = map(s.Poly.constant,(1,0))
        x = s.Poly([s.S//2,s.S//2],[0]*4)
        val = s.apply(one,s.factors(one,one,one,zero,1+x))
        g0 = 2/(arb.pi().sqrt()*arb(1).erfi())
        g1 = g0*arb(1).exp()
        m = (g1-1)/2
        d1,d0 = g1*(1-m),-g0*m
        for a,b in ((val.endpoint(0),3*d1+3*(g1+1)/2),
                    (val.diff().endpoint(0),-15*g1+3-6*d1),
                    (val.endpoint(1),arb(0)),
                    (val.diff().endpoint(1),-8*(g0+d0)/3)):
            assert a.overlaps(b) and a.rad()<arb(2)**-90


def test_hardy_inverse():
    with ctx.workprec(320):
        x = s.Poly([s.S//2,s.S//2],[0]*4)
        # Known eigenpolynomials and a separate residual evaluation.
        p = s.Poly.constant(1)
        for j in range(22):
            for h in range(4):
                q = p.mean(h)
                residual = (h+1)*q+(x-1)*q.diff()-p
                eig = (j+h+1)*q-p
                for v in (residual,eig):
                    assert v.endpoint(0).contains(0) and v.endpoint(1).contains(0)
                    assert v.cap(0)+v.e[0]<2**100
            p = p*(1-x)


def test_basis_and_projection():
    with ctx.workprec(320):
        block,e,tails = s.project(s.basis())
        assert e*10**28<s.UNIT*s.S
        assert max(tails)*10**28<s.UNIT*s.S
        for j,v in enumerate(block):
            assert all(abs(x-(i==j))<1e-26 for i,x in enumerate(v))
        with pytest.raises(ArithmeticError):
            s.project(s.basis()[:-1])


def test_denominator_and_order():
    with ctx.workprec(320):
        with pytest.raises(ArithmeticError):
            s.Poly([2*s.S],[3*s.S]).inv()
        with pytest.raises(ArithmeticError):
            s.Poly([1],[2]).diff()


def test_all_terms_pullback():
    """Check DFT orientation and reflection using the complete radial RT table."""
    with ctx.workprec(384):
        raw = s.phase.read()
        nu,_,phi = s.phase.run(raw)
        for j,clock,_,_,q2,q4 in s.table(raw,nu,phi):
            if j==173:
                break
        turn = phi+2*arb.pi()*j/s.KNOTS
        _,cone = s.phase.traces(raw)
        def trace(modes,t):
            total = arb(0)
            for m,(a,b) in modes.items():
                sn,cs = (m*t/2).sin_cos()
                total += cs*a-sn*b
            return total/s.phase.DEN
        assert clock.endpoint(0).overlaps(nu-trace(cone,turn))
        for edge,z in ((0,-1),(1,0)):
            for field,test in ((2,q2),(4,q4)):
                modes = {}
                for (f,m,k),(a,b) in raw.items():
                    if f!=field:
                        continue
                    v = ((-1)**k if z==-1 else (1,0,-1,0)[k%4])*(1+bool(k))*(1+bool(m))
                    A,B = modes.get(m,(0,0))
                    modes[m] = A+a*v,B+b*v
                assert test.endpoint(edge).overlaps(trace(modes,turn-arb(1+edge).log()/nu))


def test_lost_modes_and_negative_scale():
    # The top product mode lies beyond the stored band. For u=1, both exact
    # product coefficients are half units that will floor to zero.
    with ctx.workprec(320):
        for u in (1,s.S):
            p = s.Poly([0]*s.DEG+[s.S],[0]*4)
            a = -2*(p*s.Poly([0,u],[0]*4))
            for k in range(4):
                # T_n^(k)(1), scaled from [-1,1] into [0,1].
                def endpoint(n):
                    t=arb(1)
                    for r in range(k):
                        t*=arb(2*(n*n-r*r))/(2*r+1)
                    return t
                expected = -u*(endpoint(s.DEG-1)+endpoint(s.DEG+1))/s.S
                assert a.endpoint(1).contains(expected)
                if k<3:
                    a=a.diff()
