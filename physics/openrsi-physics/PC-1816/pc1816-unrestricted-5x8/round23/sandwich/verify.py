"""Replay the fifth-basis elimination certificates with Gaussian integers."""
from fractions import Fraction
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations
from math import isqrt
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
spec = spec_from_file_location("exact_reference", HERE.parents[1] / "round22/geometry/reference.py")
ref = module_from_spec(spec)
spec.loader.exec_module(ref)
check, matrix, norm, times = ref.check, ref.matrix, ref.norm, ref.times
BASES = [[0,2,3], [0,4,5], [1,6,7], [1,8,9]]


def product(a, b):
    return [[ref.dot(row, col) for col in zip(*b)] for row in a]


def coefficients(m):
    check(all(m[i][j] == ref.conjugate(m[j][i]) for i in range(3) for j in range(3)), "Hermiticity")
    return [m[i][i][0] for i in range(3)] + [t for i,j in combinations(range(3), 2) for t in m[i][j]]


def sum_matrices(*matrices):
    return [[tuple(map(sum, zip(*(m[i][j] for m in matrices)))) for j in range(3)] for i in range(3)]


def total_margin(X, den, U, L):
    x, l = map(matrix, (X, L))
    xl = product(x, l)
    linear = coefficients(sum_matrices(xl, product(l, x)))
    quadratic = sum(product(xl, x)[i][i][0] for i in range(3))
    residual = [den*h-den**2*k for h,k in zip(linear,U)]
    for i in range(3):
        residual[i] -= quadratic
    return Fraction(-ref.outside_bound(residual, -1), den**2)


def compression(h, a, b):
    x,y,z = ref.evaluate(a,h,a),ref.evaluate(b,h,b),ref.evaluate(a,h,b)
    return x[1] == y[1] == 0 and x[0] > 0 and x[0]*y[0] > norm(z)


def check_reference(H, word, rays):
    check(all(set(word).intersection(base) for base in BASES) and
          all(any(j in b for b in BASES) for j in word), "invalid partial word")
    h = matrix(H)
    for j in word:
        base = next(base for base in BASES if j in base)
        a,b = (rays[i] for i in base if i != j)
        check(compression(h, a, b), "indefinite partial-word plane")


def adjugate(h):
    h2 = product(h,h)
    tr = sum(h[i][i][0] for i in range(3))
    s2 = sum(h[i][i][0]*h[j][j][0] - norm(h[i][j]) for i,j in combinations(range(3), 2))
    return [[(h2[i][j][0] - tr*h[i][j][0] + (s2 if i==j else 0), h2[i][j][1] - tr*h[i][j][1])
             for j in range(3)] for i in range(3)]


def check_rotations(H, lat, longitude_cos):
    if ref.positive(H):
        return
    h = matrix(H)
    adj = adjugate(h)
    det = ref.dot(h[0], [row[0] for row in adj])
    check(det[1]==0 and det[0]<0 and max(H[:3])>0, "expected two positive eigenvalues")
    transverse = 1-lat**2  # lower bound on sqrt(1-lat**2)
    for anchor,comp in [(0,1),(1,0)]:
        if adj[anchor][anchor][0] >= 0:
            continue
        # Pick an equatorial phase separately in each companion plane.
        a,b = adj[comp][comp][0],adj[2][2][0]
        k = isqrt(norm(adj[comp][2]))
        check(a+b - lat*abs(a-b) + 2*k*transverse*longitude_cos >= 0,
              "insufficient margin for the two companion axes")


def run(label, rays=None, radius=None, lat=None, longitude_cos=None):
    data = json.loads((HERE/f"{label}.json").read_bytes())
    Us,Ls = [0]*9,[0]*9
    loss = 0
    for row in data["blocks"]:
        U,L = row["U"], row["L"]
        check(ref.positive(U) and ref.positive(L), "positive multipliers")
        H = [a-b for a,b in zip(U,L)]
        if rays is None:
            check_rotations(H, lat, longitude_cos)
            U,L = U[:3]+[0]*6,L[:3]+[0]*6
        else:
            check_reference(H,row["word"],rays)
            loss += 2*radius*max(ref.outside_bound(H,1),ref.outside_bound(H,-1))
        Us = list(map(sum, zip(Us,U)))
        Ls = list(map(sum, zip(Ls,L)))
    margin = total_margin(data["X"], data["X_den"], Us, Ls)
    check(margin > loss, f"insufficient total margin: {margin} versus {loss}")
    scope = f"at radius {radius}" if rays is not None else f"at axial bound {lat}"
    print(f"{label}: {len(data['blocks'])} partial words {scope}, positive rational margin {margin-loss}.")


def main():
    strata = ref.strata
    raw = strata.r20.CENSUS.read_bytes()
    check(ref.sha256(raw).hexdigest()==strata.r20.CENSUS_HASH, "census digest")
    base, = [h['tris'] for h in json.loads(raw)['shapes']['5x8']['hypergraphs'] if h['ha_idx']==3]
    check(base[:4]==BASES, "reference basis labels")
    r = strata.realize(base,(0,6,7),45791)
    r2 = json.loads((HERE.parents[1]/'round22/spectra/example.json').read_bytes())['rays']
    for rays in [r,r2]:
        for b in BASES:
            check(all(strata.r20.orthogonal(rays[i],rays[j]) for i,j in combinations(b,2)), "reference basis")
            check(all(any(any(z) for z in rays[i]) for i in b), "zero reference ray")
    run("ref",r,Fraction(1,100))
    run("spectrum",r2,Fraction(1,500))
    c = Fraction(86602,100000)
    check(c*c < Fraction(3,4), "cosine lower bound for 30 degrees")
    run("rotating_pairs", lat=Fraction(1,250), longitude_cos=c)
    run("rotating_pairs", lat=Fraction(1,25), longitude_cos=Fraction(9,10))


if __name__=="__main__":
    main()
