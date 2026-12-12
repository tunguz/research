"""Exact enclosures of rank-one generators for H51's six labelled bases."""
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "geometry"))
from f3_geometry import Interval, S, num, one, zero, Z, O, plus, conj, mul, scale, perp, outer

D = 1 << 40


def rational(q):
    q = F(q)
    n, d = q.numerator*S, q.denominator
    return Interval(n//d, -((-n)//d))


def angles(t):
    q = F(t)
    return rational((1-q*q)/(1+q*q)), rational(2*q/(1+q*q))


def real(x):
    return x, zero


def unitary(row):
    spec = row["unitary"]
    if spec["kind"] == "ckm":
        (a,A),(b,B),(c,C),(d,E) = map(angles, spec["half_angle_fractions"])
        phase = (num(spec["sc"])*d,E)
    elif spec["kind"] == "fourier_moduli":
        a = A = c = C = one/num(2).sqrt()
        B = one/num(3).sqrt()
        b = (num(2)/num(3)).sqrt()
        # Only the archived viable Fourier slice points are needed. Bracket
        # sin(10 degrees) via 3x-4x^3 = sin(30 degrees) on [0,1/2].
        # At 80 degrees cos(theta)=sin(10 degrees).
        deg=spec["degrees"]
        if deg in (30,150):
            phase = (num(1 if deg==30 else -1)*num(3).sqrt()/num(2),one/num(2))
        elif deg in (80,100):
            lo,hi=0,S//2
            while hi-lo>1:
                x=(lo+hi)//2
                if 6*x*S*S-8*x*x*x < S**3:
                    lo=x
                else:
                    hi=x
            v=Interval(lo,hi)
            phase=(v if deg==80 else -v,(one-v*v).sqrt())
        elif deg==90:
            phase=(zero,one)
        else:
            raise ValueError("unknown viable Fourier slice")
    else:
        raise ValueError("expected a CKM chart point")
    def ph(x,y):
        return plus(mul(real(x),phase), real(y))
    return [[ph(-c*A,-C*B*a),ph(c*a,-C*B*A),real(C*b)],
            [real(b*a),real(b*A),real(B)],
            [ph(C*A,-c*B*a),ph(-C*a,-c*B*A),real(c*b)]]


def generators(row):
    U=unitary(row)
    cos=(num(5).sqrt()-one)/num(4)
    z=(cos,(one-cos*cos).sqrt())
    powers=[O]
    for _ in range(4):
        powers.append(mul(powers[-1],z))
    axes=[tuple(O if i==j else Z for i in range(3)) for j in range(3)]
    rays=axes+[tuple(mul(U[i][j],powers[(i*k)%5]) for i in range(3))
               for k in range(5) for j in range(3)]
    lines=[outer(perp(rays[a],rays[b])) for a,b in combinations(range(18),2)]
    # Entries 0..3 in each plane group determine the full 2x2 compression.
    coeff=[(1,0,0),(0,1,0),(1,1,0),(1,0,1)]
    coeff.extend(p for p in product((1,2),range(-2,3),range(-2,3)) if p not in coeff and (p[1] or p[2]))
    cols=lines[:]
    for i in range(18):
        u,v=[rays[j] for j in range(i//3*3,i//3*3+3) if j!=i]
        for a,b,c in coeff:
            vec=tuple(plus(x,y) for x,y in zip(scale(real(num(a)),u),scale((num(b),num(c)),v)))
            cols.append(outer(vec))
    return cols,len(coeff)


def state(row, full=False):
    if full and row["recomputed_marginal_hex"]:
        h=[[(F(float.fromhex(x)),F(float.fromhex(y))) for x,y in line]
           for line in row["recomputed_marginal_hex"]]
        if not all(h[i][j] == (h[j][i][0], -h[j][i][1]) for i in range(3) for j in range(3)):
            raise ValueError("non-Hermitian input marginal")
        trace=sum(h[i][i][0] for i in range(3))
        if trace<=0:raise ValueError("nonpositive input trace")
        q=[h[i][i][0]/trace for i in range(3)]
        for i,j in combinations(range(3),2):
            q.extend(x/trace for x in h[i][j])
        return list(map(rational,q))
    diag=row["diagonal_weights"]
    return [rational(F(n,sum(diag))) for n in diag]+[zero]*6


def quantized(vector):
    centers=[];error=0
    for x in vector:
        l=x.lo*D//S
        r=-((-x.hi*D)//S)
        m=(l+r)//2
        centers.append(m);error=max(error,m-l,r-m)
    if max(abs(x) for x in centers)>D+1 or error>D:
        raise ValueError("unbounded projector")
    return centers+[error]


def write_geometry(row, path, full=False):
    columns,n=generators(row)
    with open(path,"w") as out:
        print(n,file=out)
        for v in [state(row,full),*columns]:
            print(*quantized(v),file=out)
