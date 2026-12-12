"""Exact state rigidity and twelve-setting cost for all shared-ray Hesse extensions."""
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations, permutations, product
from math import comb
from pathlib import Path
import importlib.util


ROOT = Path(__file__).resolve().parents[2]
HELPER = ROOT / "round18/hesse_extension/verify.py"
spec = importlib.util.spec_from_file_location("earlier_hesse", HELPER)
old = importlib.util.module_from_spec(spec)
spec.loader.exec_module(old)
h = old.h
E, ONE, ZERO, D = h.E, h.ONE, h.ZERO, range(3)


def check(ok, reason):
    if not ok:
        raise ValueError(reason)


def dotrow(H, v):
    return sum((H[0][k]*v[k] for k in D), ZERO)


def bernstein_inverse(n):
    nodes = [Q(j,n) for j in range(n+1)]
    rows = [[comb(n,i)*u**i*(1-u)**(n-i) for i in range(n+1)]
            + [int(i==j) for i in range(n+1)] for j,u in enumerate(nodes)]
    for i in range(n+1):
        j = next(j for j in range(i,n+1) if rows[j][i])
        rows[i],rows[j] = rows[j],rows[i]
        pivot = rows[i][i]
        rows[i] = [v/pivot for v in rows[i]]
        for j in range(n+1):
            if i != j:
                factor = rows[j][i]
                rows[j] = [a-factor*b for a,b in zip(rows[j],rows[i])]
    return [r[n+1:] for r in rows]


def control_vectors(i,j):
    s,t = Q(i,2),Q(j,4)
    # 2*i*sqrt(3) t = 2*(1+2 omega) t.
    u = E(3+t*t)
    v = E(s*(3-t*t+2*t), 4*s*t)
    return (ZERO,u,v), (ZERO,ZERO-v.conj(),u)


WEIGHTS = {0: 9, 1: 9, 2: 9, 3: 9, 4: 9, 5: 9, 9: 9, 17: 180, 18: 9, 19: 41, 21: 9, 24: 9, 27: 9, 30: 9, 33: 9, 34: 22, 36: 9, 39: 9, 42: 9, 43: 22, 45: 9, 48: 9, 49: 41, 51: 9, 54: 9, 57: 9, 58: 22, 60: 9, 63: 9, 64: 41, 66: 9, 69: 9}

B2,B4 = bernstein_inverse(2),bernstein_inverse(4)
POINTS = {(i,j):control_vectors(i,j) for i,j in product(range(3),range(5))}


def nonnegative_grid(data):
    # Exact tensor-product Bernstein controls of a bidegree <= (2,4) polynomial.
    part = [[sum(B2[i][u]*data[u,v] for u in range(3)) for v in range(5)] for i in range(3)]
    return all(sum(B4[j][v]*part[i][v] for v in range(5))>=0
               for i,j in product(range(3),range(5)))


def fifth_compression(H,choice):
    # choice is the vector retained in the perpendicular plane together with e0.
    alpha = H[0][0]
    if alpha.b or alpha.a < 0:
        return False
    low,det = {},{}
    for ij,vs in POINTS.items():
        v = vs[choice]
        b = h.form(H,v,v)
        c = dotrow(H,v)
        d = alpha*b - c*c.conj()
        check(b.b==d.b==0, "non-real principal minors")
        low[ij],det[ij] = b.a,d.a
    return nonnegative_grid(low) and nonnegative_grid(det)


def state_inequalities():
    witnesses = {}
    for k,basis in enumerate(h.BASES):
        for n,(a,b,c) in enumerate(permutations(basis)):
            for p,gamma in enumerate(h.ROOTS):
                H = old.combine((E(-1),old.outer(a,a)), (ONE,old.outer(c,c)),
                                (ZERO-gamma,old.outer(a,b)), (ZERO-gamma.conj(),old.outer(b,a)))
                for A in h.BASES:
                    check(any(h.positive_on_plane(H,v) for v in A), "no Hesse word")
                if h.positive_on_plane(H,h.AXES[0]) or any(fifth_compression(H,t) for t in (0,1)):
                    witnesses[18*k+3*n+p] = H
    return witnesses


def rigidity():
    witnesses = state_inequalities()
    coeff = WEIGHTS
    check(set(witnesses) == set(coeff), "changed word family")
    check(all(type(n) is int and n>0 for n in coeff.values()), "positive weights")
    vecs = []
    for i,H in witnesses.items():
        check(sum((H[j][j] for j in D),ZERO)==ZERO, "not traceless")
        check(all(H[j][k]==H[k][j].conj() for j,k in product(D,repeat=2)), "not Hermitian")
        vecs.append([r for row in H for z in row for r in (z.a,z.b)])
    check(all(sum(n*t for n,t in zip((coeff[k] for k in witnesses),col))==0
              for col in zip(*vecs)), "positive dependence")
    check(h.rational_rank(vecs)==8, "traceless span")
    print(f"{len(witnesses)} globally valid word inequalities, positive dependence and rank eight: G=I/3.")


def cost():
    rays,settings = old.points_and_settings()
    reps = old.expose_words(rays,settings)
    check(set(reps)==set(range(1,12)), "missing exposed setting")
    for j,(word,H) in reps.items():
        support = set()
        for i in word:
            v = old.LINES[i]
            check(h.positive_on_plane(H,v), "unexposed word")
            line, = [k for k,r in enumerate(rays) if h.dot(v,r)==ZERO and h.form(H,r,r)==ZERO]
            support.add(line)
        check(support==settings[j], "wrong line support")
        projectors = [old.outer(rays[k],rays[k]) for k in sorted(support)]
        check(h.rational_rank([[t for row in M for z in row for t in (z.a,z.b)]
                               for M in projectors]) == 4, "normalization not unique")
    h.verify_attainment()

    words = tuple(product(*h.BASES))
    def killed(w,setting):
        return all(any(h.dot(rays[k],v)==ZERO for v in w) for k in setting)

    exclusive = [w for w in words if all(not killed(w,S) for S in settings[1:])]
    check(len(exclusive)==6 and all(killed(w,settings[0]) for w in exclusive), "omitted-setting words")
    exceptions = []
    for v in rays[1:]:
        normal = old.perp(h.AXES[0],v)
        if not any(h.same_ray(normal,r) for r in exceptions):
            exceptions.append(normal)
    check(len(exceptions)==8, "exceptional fifth rays")
    classes = []
    for p in exceptions:
        q = old.perp(h.AXES[0],p)
        if not any(h.same_ray(p,x) or h.same_ray(q,x) for x in classes):
            classes.append(p)
        check(any(all(not killed(w+(v,),S) for S in settings[1:])
                  for w,v in product(exclusive,(p,q))), "exceptional cover by eleven")
    check(len(classes)==4, "exceptional unordered fifth bases")
    print("Eleven distinct Bob supports forced; six missing words and four exceptional fifth bases checked.")


if __name__ == "__main__":
    old.transitivity()
    rigidity()
    cost()
