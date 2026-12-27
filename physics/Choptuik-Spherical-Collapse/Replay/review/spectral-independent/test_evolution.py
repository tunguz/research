"""Analytic and adversarial tests of the fresh Stage 2 panel code."""
import math
import numpy as np
import pytest
import evolution as E
from flint import arb, arb_mat, ctx


@pytest.fixture(autouse=True)
def precision():
    with ctx.workprec(160):
        yield


def test_dilation_identity():
    nu = arb(7)/41
    D, e = E.basis(nu)
    K = E.eye(E.N)
    K[0,0] = 0
    assert (D+D.transpose()+nu*(K+e*e.transpose())).contains(arb_mat(E.N,E.N))
    assert (e.transpose()*e)[0,0].contains(6400)


def test_centered_shift():
    B = [arb_mat([[k-3]]) for k in range(6)]
    H = E.centered(B,arb_mat([[5]]),arb(3))
    for j in range(-5,6):
        t = arb(j)/5
        expected = 3*(5+sum((k-3)*((1+t)/2)**k for k in range(6)))
        assert sum(a[0,0]*t**k for k,a in enumerate(H)).overlaps(expected)


def test_legendre_product_all_moments():
    # Reconstruction and pairwise products, including odd moments.
    poly = []
    for j in range(E.ORDER+1):
        r = arb_mat(1,E.ORDER+1)
        r[0,j] = 1
        poly.append(r)
    L = list(E.legendre(poly))
    G = E.inner_sum(A.transpose()*A/(2*j+1) for j,A in enumerate(L))
    for i in range(E.ORDER+1):
        for j in range(E.ORDER+1):
            assert G[i,j].overlaps(arb(0) if (i+j)%2 else arb(1)/(i+j+1))


def test_variable_shear_exact_grams():
    # A(t) = t^5 * E_01. The only off-diagonal entry of the
    # transition from s to t is (t^6-s^6)/6.
    nu = arb(1)/8
    D, e = E.basis(nu,3)
    B = [-D]+[arb_mat(3,3)]*4+[arb_mat([[0,1,0],[0,0,0],[0,0,0]])]
    (F,O,C,H),error = E.panel(B,arb(1),D,e,nu,bands=(1,1,1))
    assert error.is_zero()
    f = E.eye(3)
    f[0,1] = arb(1)/6
    assert F.overlaps(f)
    assert O[0][0,1].overlaps(arb(1)/42)
    assert O[0][1,1].overlaps(arb(1)/468)
    assert C[0][0,0].overlaps(1+arb(2)/91)
    assert C[1][0,0].overlaps(arb(2)/91)
    assert C[1][0,1].overlaps(arb(1)/7)
    assert C[1][0,2].overlaps(arb(3).sqrt()/7)
    # First observed coordinate picks up signal (t^6-s^6)/6
    # from either control, plus the direct bulk impulse.
    assert H[0][0] > arb(1)/2+arb(1)/637
    assert H[0][1] > arb(1)/637


def test_time_order_and_noncommuting_concatenation():
    # A(t) = E_01 + 2t E_12, [A(s),A(t)] != 0 in general.
    nu = arb(1)/8
    D,e = E.basis(nu,3)

    def sub(start,h):
        B = [arb_mat([[0,1,0],[0,0,2*start],[0,0,0]])-D,
             arb_mat([[0,0,0],[0,0,2*h],[0,0,0]])]
        return E.panel(B,h,D,e,nu,bands=(1,1,1))[0]

    h = arb(1)/3
    a,b = sub(0,h),sub(h,1-h)
    direct = sub(0,arb(1))
    joined = E.join(a,b)
    assert joined[0][0,2].overlaps(h)
    assert not E.join(b,a)[0].overlaps(direct[0])
    assert joined[0].overlaps(direct[0])
    for j in (1,2):
        for x,y in zip(direct[j],joined[j],strict=True):
            # The positive Taylor shifts depend on the subdivision.
            assert E.frobenius(x-y) < arb("1e-40")


def test_dissipation_and_causal_norm():
    # In dimension 2, D = diag(0,-nu), e=(0,1). For beta=0
    # the passivity bound removes the anchor contribution completely.
    n = 2
    nu = arb(3)/16
    D,e = E.basis(nu,n)
    h = arb(1)/2
    (F,O,C,H),err = E.panel([arb_mat(n,n)], h, D, e, nu, bands=(1,1))
    expected = (1-(-2*nu*h).exp())/(2*nu)
    assert err > 0
    assert F[1,1].overlaps((-nu*h).exp())
    assert expected <= O[1][1,1].upper()
    assert expected <= C[1][1,1].upper()
    exact_hs = (h-expected)/(2*nu)
    assert H[1][1] > exact_hs
    assert H[1][1] <= h*h/2
    assert H[0][1] < arb("1e-36")


def test_reject_failed_tail_majorant():
    with pytest.raises(ValueError,match="denominator"):
        E.solve([E.eye(2)], E.eye(2), [arb(4)],3)


def test_interval_roundtrip_and_overflow():
    for x in (arb(0),arb(-1)/7,arb(1)/3,arb("-2.6 +/- 1e-24"),arb((1,-150))):
        assert E.decode(E.encode(x)).contains(x)
    with pytest.raises(OverflowError):
        E.encode(arb(2**25))
    with pytest.raises(OverflowError):
        E.encode(arb(0,1))
    with pytest.raises(ValueError,match="length"):
        E.unpack(bytes(E.SIZE-1))


def test_binary64_decoding():
    values = [0.,-0.,math.ldexp(1.,-1074),math.nextafter(1.,2.),
              -math.ldexp(2.-2.**-52,1023),-(2**53-1)/2**42]
    for a,x in zip(arb_mat(np.array([values],dtype="<f8").tolist()).entries(),values,strict=True):
        m,d = x.as_integer_ratio()
        assert a.is_exact() and a == arb(m)/d


def test_direct_residual_probe_on_quintic():
    import evolution_probe as probes

    h = arb(1)/4
    q = arb_mat(81,1,[0,1]+[0]*79)
    B = [arb_mat(81,81) for _ in range(6)]
    B[5][0,1] = h
    order = probes.ORDER+1
    moments = arb_mat(order,order,[arb(1)/(1+i+j) for i in range(order) for j in range(order)])
    endpoint,costs,error = probes.local(B,q,[(E.eye(81),1)],h,moments)
    assert error.is_zero()
    assert endpoint[0,0].overlaps(h/6)
    assert costs[0].overlaps(h*(1+h*h/468))


def test_reject_unknown_packet(tmp_path):
    import json

    path = tmp_path/"fake.bin"
    path.write_bytes(b'bad')
    path.with_suffix(".json").write_text(json.dumps({"blocks_sha256":E.digest(path)}))
    with pytest.raises(ValueError,match="integrity"):
        next(E.read_blocks(path))


def test_block_order_roundtrip():
    A = E.eye(81)
    b = tuple(tuple(arb(2*i+j)/7 for j in range(2)) for i in range(3))
    a = (A, (2*A,3*A,4*A), (5*A,6*A), b)
    f, o, c, h = E.unpack(E.pack(a))
    for j, x in enumerate((f,*o,*c),start=1):
        assert x.contains(A*j)
    assert all(h[i][j].contains(b[i][j]) for i in range(3) for j in range(2))
