"""Independent identities, a second angular grid and fail-closed probes."""
import json
from fractions import Fraction as Q
from math import comb
import pytest
from flint import arb as R,ctx
import contact
import end
import mass
import spectral
import verify


def test_bernstein_columns():
    for d in (0,1,3,7,24):
        for a,b in [(-334,128),(0,1000),(-211,-189)]:
            scale,rows=contact.columns(d,a,b)
            for t in [Q(0),Q(1),Q(4,11)]:
                powers=[comb(d,j)*t**j*(1-t)**(d-j) for j in range(d+1)]
                for i,row in enumerate(rows):
                    assert sum(v*u for v,u in zip(row,powers,strict=True))/scale==((a+(b-a)*t)/1000)**i


def test_contact_without_collection():
    n,k,w,p,z=map(Q,('-.27','.5', '.1','-.13','.74'))
    M=Q('.35')
    f=z**10
    q=z**4*n+Q(2,3)*(z**4-f)*(w-p)+(1-z**4)*p
    F=lambda K,Z,q:(2*K-1)*Z+2*(K+1)*q**3-3*K*q
    def D(i):return 1+k+(Q(i,4)-k)*z**(4+i)
    for i in range(2):
        K=(1+Q(i,4))*(1+k)/D(i)-1
        for j in range(2):
            X=z**(4-j)*D(j)/(1+Q(j,4))
            a=X*F(K,f*w+(1-f)*M,q)-f*(F(k,w,n)+Q(5,2)*(1-X)*(M-w))
            b=contact.corner(i,j).eval([n,k,w,p,z])
            assert Q(b)*(1-z)*z**(4-j)==D(i)*a<0


def test_periodic_modes_and_orientation():
    field=[[0]*69 for _ in range(61)]
    field[1][35]=2**64  # (1-x/4) sin phase
    y=spectral.lift(field,diff=True,phase=True)
    assert not any(y.im)
    assert [(j-spectral.BASE,int(v)) for j,v in enumerate(y.re) if v]==[
        (-spectral.STEP,-spectral.DEN//8),(spectral.STEP,-spectral.DEN//8)]
    assert y.l1()==R('.25')


def test_wrong_frequency_fails():
    with ctx.workprec(144),pytest.raises(ArithmeticError,match='residual'):
        spectral.run(R(2))


def test_second_grid():
    with ctx.workprec(144):
        T=verify.enclosure(json.loads(verify.SPECTRAL.read_text())['T'])
        work=spectral.run(T,nr=2048,nt=320,n=8192)
        assert Q(mass.launch(work)['Y_initial'])<Q('.00018')


def test_mass_guard():
    with ctx.workprec(96),pytest.raises(ArithmeticError,match='negative square'):
        mass.response(R('.15'),R('.22'))


def test_end():
    assert len(end.identities())==29
    out=end.contraction()
    assert Q(out['lip'])<Q('.171') and Q(out['ADM_excess'])<Q('5.28e-7')
    with pytest.raises(ArithmeticError):
        end.Bound(1,1).invert(0)
