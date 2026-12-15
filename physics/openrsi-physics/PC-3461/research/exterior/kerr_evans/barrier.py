"""Search for cubic weights for the comparison argument.

Only needed to repeat the search. Lean checks the proposed integers, so
no floating-point optimization routine enters the proof.
"""
import json
from pathlib import Path
import zlib

import numpy as np
from scipy.optimize import linprog

DATA = Path(__file__).resolve().parents[3] / "lean" / "evans_data"
UNIT = 10**8


def find(side):
    data = json.loads(zlib.decompress((DATA / (side+"0.json.z")).read_bytes()))
    a = np.array(data["a"], float).transpose(2, 0, 1) / float(2**416)
    f = np.array(data["g"][1:]+[0], float) / float(2**416)
    w = abs(a)
    for i in range(20):
        w[:, i, i] = a[:, i, i]

    # For each i and k, the coefficient of x^k in the row inequality
    # is linear in d[j,l]. Enforce nonnegativity of all prefix sums.
    d = np.zeros((23, 20, 4, 20))
    for k in range(4):
        d[k:k+20, :, k, :] = (.75+k)*f[:, None, None]*np.eye(20) - w
    h = d.cumsum(axis=0).reshape((-1,80))
    weights = np.repeat(np.array([1., 1000., 1e6, 1e9]), 20) if side=="inner" else np.ones(80)
    h *= weights
    norm = abs(h).max(axis=1)
    norm[norm == 0] = 1.
    target = (np.arange(len(h)) >= 20)*(3/norm + .0002)
    res = linprog(np.ones(80), -h/norm[:, None], -target, bounds=(.25, None))
    if not res.success:
        raise ArithmeticError(res.message)
    cols = [[round(v*UNIT) for v in row] for row in (res.x*weights).reshape((4,20))]
    if side == "inner":
        lead = cols[0]
        lead[4] = lead[14] = 12*round(lead[4]/12)
        lead[7] = lead[17] = lead[4]*5//12
        for i in (5,6,8,9):
            lead[i+10] = lead[i]
        lead[10] = max(lead[10], (325*lead[4]+780*lead[7]+1025)//1026)
        for i in range(4):
            lead[i] = max(lead[i],lead[i+10])
    values = np.array(cols,float).reshape(-1)/UNIT
    margins = (h*(values/weights)).sum(axis=1)[20:]
    if min(margins) < 1 or min(values) < .1 or max(values) > 1e12:
        raise ArithmeticError((side,min(margins),min(values),max(values)))
    print("def", side, ": Cubic := ![")
    print(",\n".join("  !["+", ".join(map(str,row))+"]" for row in cols)+"]")


if __name__ == "__main__":
    for name in ("inner", "outer"):
        find(name)
