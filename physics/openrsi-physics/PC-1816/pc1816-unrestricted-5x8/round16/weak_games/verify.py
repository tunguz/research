"""Verify a first-level moment matrix for a classically nontrivial 46-zero game."""
from fractions import Fraction
import importlib.util
from itertools import combinations, product
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent


def require(condition, message):
    if not condition:
        raise ValueError(message)


def psd_rank(matrix):
    """Eliminate exact positive pivots; every zero pivot must have zero row."""
    a = [list(map(Fraction, row)) for row in matrix]
    rank = 0
    for i in range(len(a)):
        pivot = a[i][i]
        require(pivot >= 0, "negative Schur pivot")
        if pivot == 0:
            require(not any(a[i][i:]), "nonzero row at zero pivot")
            continue
        rank += 1
        for j in range(i+1,len(a)):
            for k in range(j,len(a)):
                a[j][k] -= a[i][j]*a[i][k]/pivot
    return rank


def has_strategy(zeros):
    for alice in product(range(3), repeat=5):
        allowed = [[True]*3 for _ in range(6)]
        for i,a,j,b in zeros:
            if alice[i] == a:
                allowed[j][b] = False
        if all(any(row) for row in allowed):
            return True
    return False


def run():
    d = json.loads((HERE/"gram.json").read_text())
    src = HERE.parent/"control25"/"verify.py"
    spec = importlib.util.spec_from_file_location("finite25",src)
    finite = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(finite)
    plane = finite.Geometry()
    require(d["alice"]==[0,30,154,384,515] and d["bob"]==[5,2,59,266,188,155],"template IDs")
    full = {(i,a,j,b) for i,u in enumerate(d["alice"]) for j,v in enumerate(d["bob"])
            for a,h in enumerate(plane.bases[u]) for b,k in enumerate(plane.bases[v])
            if k in plane.neighbours[h]}
    zeros = {tuple(z) for z in d["zeros"]}
    require(len(zeros)==46 and len(full)==66 and zeros<=full, "template weakening")
    require(not has_strategy(zeros), "classical strategy")
    require(all(has_strategy(zeros-{e}) for e in zeros), "support is not minimal")

    g = d["gram"]
    n = 23
    require(len(g)==n and all(len(row)==n and all(type(x) is int for x in row) for row in g)
            and all(g[i][j]==g[j][i] for i,j in combinations(range(n),2)), "matrix format")
    den = d["denominator"]
    require(type(den) is int and den>0 and g[0][0]==den and psd_rank(g)==20, "normalization or rank")
    # Each outcome vector is a linear combination of the columns in the record.
    ident = [(0,1)]
    slots = [[[(2*i+1,1)],[(2*i+2,1)],[(0,1),(2*i+1,-1),(2*i+2,-1)]]
             for i in range(11)]
    def dot(x,y):
        return sum(a*b*g[i][j] for i,a in x for j,b in y)
    for basis in slots:
        require(all(dot(x,y)==0 for x,y in combinations(basis,2)), "within-setting orthogonality")
        require(all(dot(x,ident)==dot(x,x)>0 for x in basis), "outcome norms")
    for i,a,j,b in product(range(5),range(3),range(6),range(3)):
        p=dot(slots[i][a],slots[5+j][b])
        require(p>=0 and (p==0) == ((i,a,j,b) in zeros), "bad pair moment")
    print("Exact rank-20 first-level moment matrix. All 270 pair entries are nonnegative, "
          "with exactly the 46 required zeros. Every one-zero deletion restores a classical strategy.")


if __name__=="__main__":
    run()
