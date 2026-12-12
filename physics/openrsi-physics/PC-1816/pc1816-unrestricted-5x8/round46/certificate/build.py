"""Optional discovery only. Replay uses neither SciPy nor NumPy."""
from fractions import Fraction
from math import lcm
import json
import numpy as np
import scipy.sparse as sp
from scipy.optimize import linprog
from distances import ARCHIVE, forms, templates, verify


def solve(line):
    n, eq, pos = forms(line)
    rows = eq + pos
    i, j, v = zip(*[(u, k, a) for k, row in enumerate(rows) for u, a in row.items()])
    A = sp.coo_matrix((v, (i, j)), shape=(n, len(rows))).tocsr()
    A = sp.hstack((A, -A[:, :len(eq)]), format="csr")
    b = np.zeros(n)
    b[0] = -1.
    r = linprog(np.ones(A.shape[1]), A_eq=A, b_eq=b)
    if not r.success:
        raise RuntimeError(r.message)
    r.x[:len(eq)] -= r.x[len(rows):]
    for bound in (1000, 100000, 1000000):
        coeff = [Fraction(float(t)).limit_denominator(bound) for t in r.x[:len(rows)]]
        den = lcm(*(f.denominator for f in coeff))
        terms = [[k, int(den*f)] for k, f in enumerate(coeff) if f]
        try:
            multiple = verify(line, terms)
        except ValueError:
            continue
        print(line, len(terms), multiple, flush=True)
        return terms
    raise RuntimeError("no verified dual")


if __name__ == "__main__":
    data = {line: solve(line) for line in templates()}
    ARCHIVE.write_text(json.dumps(data, sort_keys=True, separators=(",", ":"))+"\n")
