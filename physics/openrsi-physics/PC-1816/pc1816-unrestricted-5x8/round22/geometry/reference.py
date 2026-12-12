"""Exact three-word positive-decomposition test and projector margin at the two reference geometries."""
from fractions import Fraction as Q
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations
from math import isqrt
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
spec = spec_from_file_location("round21_strata", HERE.parents[1] / "round21/strata/verify.py")
strata = module_from_spec(spec)
spec.loader.exec_module(strata)
times = strata.r20.times


def check(ok, message):
    if not ok:
        raise ValueError(message)


def conjugate(z):
    return z[0], -z[1]


def norm(z):
    return z[0]*z[0] + z[1]*z[1]


def dot(row, col):
    entries = [times(a, b) for a, b in zip(row, col)]
    return sum(z[0] for z in entries), sum(z[1] for z in entries)


def evaluate(a, form, b):
    return dot([conjugate(z) for z in a], [dot(row, b) for row in form])


def matrix(coefficients):
    check(len(coefficients) == 9 and all(type(x) is int for x in coefficients), "invalid Hermitian")
    h = [[(0, 0)]*3 for _ in range(3)]
    for i in range(3):
        h[i][i] = coefficients[i], 0
    for (i,j), x, y in zip(combinations(range(3), 2), coefficients[3::2], coefficients[4::2]):
        h[i][j] = x, y
        h[j][i] = x, -y
    return h


def positive(coef):
    h = matrix(coef)
    a,b,c = coef[:3]
    x,y,z = h[0][1], h[0][2], h[1][2]
    det = a*b*c + 2*times(times(x,z),conjugate(y))[0] - a*norm(z) - b*norm(y) - c*norm(x)
    return a > 0 and a*b > norm(x) and det > 0


def outside_bound(coef, sign):
    # Find the smallest integer b for which bI - sign*H is positive definite.
    def above(b):
        c = [-sign*v for v in coef]
        c[:3] = [v+b for v in c[:3]]
        return positive(c)
    bound = sum(map(abs,coef)) + 1
    lo,hi = -bound, bound
    check(not above(lo) and above(hi), "spectral bracket")
    while hi-lo > 1:
        mid = (lo+hi)//2
        if above(mid):
            hi = mid
        else:
            lo = mid
    return hi


def verify_configuration(name, cert, rays, bases, keys, radius, expected_bounds, expected_margin):
    support = strata.r20
    check(len(rays)==13 and all(len(r)==3 and all(len(z)==2 and all(type(t) is int for t in z)
          for z in r) for r in rays), "invalid Gaussian-integer rays")
    check(all(support.orthogonal(rays[i],rays[j]) for row in bases for i,j in combinations(row,2))
          and support.orthogonal(rays[0],rays[1]), "wrong perpendicularities")
    actual = set()
    for a,b in combinations(rays, 2):
        v = support.normal(a,b)
        actual.add(tuple(j for j,r in enumerate(rays) if support.orthogonal(v,r)))
    check(actual == set(keys[len(rays):]), "unintended plane")
    words, forms = cert["words"], cert["forms"]
    check(len(words) == len(forms) == len(set(map(tuple,words))) == 3, "three distinct words required")
    total = [0]*9
    bounds = []
    for word, input_form in zip(words, forms):
        check(len(word) == 5 and all(i in row for i,row in zip(word,bases)), "invalid census word")
        form = input_form.copy()
        form[:3] = [k+2 for k in form[:3]]
        h = matrix(form)
        for j in set(word):
            base = next(row for row in bases if j in row)
            a,b = (rays[i] for i in base if i != j)
            x,y,z = evaluate(a,h,a), evaluate(b,h,b), evaluate(a,h,b)
            check(x[1] == y[1] == 0 and x[0] > 0 and x[0]*y[0] > norm(z), "plane compression")
        total = [a+b for a,b in zip(total,form)]
        bounds.append((outside_bound(form,-1), outside_bound(form,1)))
    margin = -outside_bound(total,1)
    check(margin > 0 and all(min(row)>0 for row in bounds), "invalid spectral bounds")
    p,q = radius.numerator,radius.denominator
    loss = 0
    for lo,hi in bounds:
        check(radius**2 <= Q(lo,lo+hi), "expectation angle bound")
        radicand = lo*hi*(q*q-p*p)
        upper_root = isqrt(radicand) + 1
        loss += 2*p*upper_root + (lo-hi)*p*p
    check(loss < margin*q*q, "sum margin at the stated radius")
    check(bounds == expected_bounds and margin == expected_margin,
          "reference fingerprint")
    print(f"Three words at {name}: sum margin {margin}, spectral brackets {bounds}.")
    print(f"At projector radius {radius}, the loss is at most {Q(loss,q*q)}.")
    print("No shared marginal admits positive decompositions for all three words.")


def main():
    support = strata.r20
    data = support.CENSUS.read_bytes()
    check(sha256(data).hexdigest() == support.CENSUS_HASH, "census digest")
    bases, = [e["tris"] for e in json.loads(data)["shapes"]["5x8"]["hypergraphs"] if e["ha_idx"] == 3]
    triple = (0,6,7)
    rel, keys = strata.closure(bases, triple)
    check(rel == (0,1), "wrong profile")

    cert = json.loads((HERE/"reference.json").read_bytes())
    check(cert["seed"] == 45791 and tuple(cert["triple"]) == triple, "wrong chart")
    verify_configuration("seed 45791", cert, strata.realize(bases, triple, cert["seed"]), bases, keys,
                         Q(67,500), [(764398,215921),(715729,230139),(693852,239983)], 350882)
    cert = json.loads((HERE/"spectrum_words.json").read_bytes())
    rays = json.loads((HERE.parent/"spectra/example.json").read_bytes())["rays"]
    verify_configuration("the spectrum-test geometry", cert, rays, bases, keys, Q(23,200),
                         [(578957,184439),(509292,193956),(601323,217086)], 243524)


if __name__=="__main__":
    main()
