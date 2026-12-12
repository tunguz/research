"""For each word, find Z in K_w^* with tr Z = 0 maximising a random linear functional (numerical),
to see which words have I/3 on the boundary of K_w and what the supporting Z look like."""
import json
import numpy as np, cvxpy as cp
from mub_common import *

def boundary_Z(w, R):
    Z = cp.Variable((3, 3), hermitian=True)
    cons = [cp.real(cp.trace(Z)) == 0, Z << np.eye(3), Z >> -np.eye(3)]
    for x in range(4):
        U = PLANES[x][w[x]]
        cons.append(U.conj().T @ Z @ U >> 0)
    pr = cp.Problem(cp.Maximize(cp.real(cp.trace(R @ Z))), cons)
    pr.solve(solver=cp.CLARABEL)
    return pr.value, Z.value

if __name__ == '__main__':
    HB = herm_basis()
    res = {}
    for w in WORDS:
        best = 0
        Zb = None
        for k, B in enumerate(HB):
            for sgn in (1, -1):
                v, Zv = boundary_Z(w, sgn * B)
                if v > best + 1e-7:
                    best, Zb = v, Zv
        key = ''.join(map(str, w))
        if Zb is not None:
            ev = np.linalg.eigvalsh((Zb + Zb.conj().T) / 2)
            res[key] = {'max_lin': best, 'eig': ev.tolist()}
    print('words with nonzero boundary Z:', len(res))
    hesse = []
    for w in WORDS:
        S = sum(np.outer(RAYS[x][w[x]], RAYS[x][w[x]].conj()) for x in range(4))
        ev = np.linalg.eigvalsh(S)
        if ev[0] < 1e-9:
            hesse.append(''.join(map(str, w)))
    print('Hesse (coplanar) words:', len(hesse), hesse)
    print('boundary words that are Hesse:', [k for k in res if k in hesse])
    ex = list(res.items())[:5]
    for k, v in ex:
        print(k, v)
    json.dump({'boundary': res, 'hesse': hesse}, open('zcert.json', 'w'), indent=1)
