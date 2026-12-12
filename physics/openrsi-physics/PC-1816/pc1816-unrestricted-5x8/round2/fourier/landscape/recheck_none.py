import json, numpy as np
from fl_common import *
S = Setup()
A = json.load(open('w_map.jsonl.active.json'))
d = np.load('closed_600.npz'); packed, sizes = d['packed'], d['sizes']
recs = [json.loads(l) for l in open('pool600_wtest.jsonl')]
und = [r for r in recs if r.get('meetsW') is None]
I3 = np.eye(3) / 3
for r in und:
    T = bool_to_bits(np.unpackbits(packed[r['i']])[:NW].astype(bool))
    E = S.elig(T)
    # distance from cone(E) slice to W_A: min ||G1 - G2|| with G1 in R(T), G2 in W_A -> use two G's: emulate by
    # minimizing ||G - I/3|| over R(T) cap W_A with relaxed tolerance, and separately min dist over R(T) to I/3
    P = GProblem(S); P.add_cone(E)
    for w in A: P.add_word(w)
    res = []
    for tol in (1e-8, 1e-6):
        st, G, obj, sol = P.solve(D=np.diag([0, 0, 1.0]), tol=tol, max_iter=500)
        res.append((tol, st, None if G is None else round(float(np.real(G[2, 2])), 6)))
    # also: feasibility with W_A only via ball: min G33 over R(T) alone
    P2 = GProblem(S); P2.add_cone(E)
    st2, G2, obj2, _ = P2.solve(D=np.diag([0, 0, 1.0]))
    print(r['size'], r.get('status'), res, '| R(T) alone min G33', st2, round(obj2, 6), 'eig', None if G2 is None else np.round(np.linalg.eigvalsh(G2), 4))
