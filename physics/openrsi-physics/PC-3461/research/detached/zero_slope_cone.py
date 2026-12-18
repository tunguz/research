"""Exact Bernstein matrix test for the fixed-slope variation. See zero_slope_cone.md."""
from fractions import Fraction as F
from itertools import product

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

C = (
    (-2011, -1205, -2011, -498, 1408),
    (-1205, -2011, -670, -1458, 1156),
    (-2011, -670, 1124, -1086, 217),
    (-498, -1458, -1086, -2011, -2011),
    (1408, 1156, 217, -2011, 1237),
)
BMIN, GMIN, AMAX, UMAX, VMAX = map(F, ("2.60", ".60", ".24", ".12", ".36"))
RATE = F(14,25)


def jac(t, t2, G, A, U, V):
    """Jacobian of f/b in (G,A,b,U,V), with t=1/b and t2 standing for t^2."""
    return (
        (0, t, -A*t2, 0, 0),
        (0, -F(1,2), -U*t2, t, 0),
        (-6*t, 0, F(1,2)+(6*G-2)*t2, 0, 0),
        (t*V, 0, -G*V*t2, -1, t*G),
        (0, 0, 10*U*t2, -10*t, F(3,2)),
    )


def form(d):
    cd = tuple(tuple(sum(a*b for a,b in zip(row,col)) for col in zip(*d)) for row in C)
    return [[cd[i][j]+cd[j][i]-RATE*C[i][j] for j in range(5)] for i in range(5)]


def positive(m):
    assert all(type(x) is F for row in m for x in row)
    assert all(m[i][j] == m[j][i] for i in range(5) for j in range(5))
    pivots = []
    for k in range(5):
        p = m[k][k]
        assert p > 0, (k,p)
        pivots.append(p)
        for i in range(k+1,5):
            for j in range(k+1,5):
                m[i][j] -= m[i][k]*m[k][j]/p
    return min(pivots)


def verify():
    assert BMIN**2 > 5 and BMIN**2 < 8
    assert 12*BMIN/(BMIN**2+4) < 3
    assert 3*UMAX == VMAX and 2*UMAX < BMIN*AMAX
    start = F(1,1024)
    ratio = 128*start
    dG = 1+start+24*ratio**2/(1-ratio)
    ell = 6*start*dG/(1-8*start)**2
    assert ell < F(".009") < F(".01")
    grid = [i/(10*BMIN) for i in range(11)]
    assert grid[0] == 0 and grid[-1] == F(5,13)
    pivots=[]
    for l,h in zip(grid,grid[1:]):
        gmax = min(F(1),(1/l**2+4)/12) if l else F(1)
        assert GMIN <= gmax
        bernstein = ((l,l*l),((l+h)/2,l*h),(h,h*h))
        for point in product((GMIN,gmax),(0,AMAX),(0,UMAX),(0,VMAX)):
            for t,t2 in bernstein:
                pivots.append(positive(form(jac(t,t2,*point))))
    assert len(pivots)==480
    print("PASS forward barriers and 480 strictly positive rational matrices")
    print("Least elimination pivot",min(pivots))


if __name__ == "__main__":
    verify()
