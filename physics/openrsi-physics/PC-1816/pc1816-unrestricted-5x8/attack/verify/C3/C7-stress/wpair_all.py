"""NUMERICAL (beyond the claim): for pairs of the 7 clique words, is
W ∩ K_pair nonempty, with W computed from ALL 2187 words (any PSD G, tr G = 3)?
Saves G when feasible.  Usage: wpair_all.py start stop"""
import itertools, json, sys, time
import numpy as np
import cvxpy as cp
import geom as g
from wpair import VP

def run(pair, Omega):
    G = cp.Variable((3, 3), hermitian=True)
    cons = [G >> 0, cp.real(cp.trace(G)) == 3]
    for w in Omega:
        acc = 0
        for p in g.WORD_SLOTS[w]:
            X = cp.Variable((2, 2), hermitian=True)
            cons.append(X >> 0)
            acc = acc + VP[p] @ X @ VP[p].conj().T
        cons.append(acc == G)
    Ls, Ps = g.eligible(list(pair))
    acc = 0
    if Ls:
        c = cp.Variable(len(Ls), nonneg=True)
        acc = acc + sum(c[q] * np.outer(g.LINES_N[k], np.conj(g.LINES_N[k])) for q, k in enumerate(Ls))
    for p in Ps:
        X = cp.Variable((2, 2), hermitian=True)
        cons.append(X >> 0)
        acc = acc + VP[p] @ X @ VP[p].conj().T
    cons.append(acc == G)
    prob = cp.Problem(cp.Minimize(0), cons)
    prob.solve(solver=cp.CLARABEL)
    return prob.status, G.value

if __name__ == '__main__':
    a, b = int(sys.argv[1]), int(sys.argv[2])
    cl = json.load(open('clique_result.json'))['clique']
    pairs = list(itertools.combinations(cl, 2))[a:b]
    t0 = time.time()
    for u, v in pairs:
        st, Gv = run((u, v), range(len(g.WORDS)))
        rec = {'pair': [g.WORDS[u], g.WORDS[v]], 'status': st,
               'G': None if Gv is None else [[[float(Gv[i, j].real), float(Gv[i, j].imag)] for j in range(3)] for i in range(3)],
               'eig_over3': None if Gv is None else (np.linalg.eigvalsh(Gv) / 3).tolist(), 'time': round(time.time() - t0, 1)}
        print(json.dumps(rec), flush=True)
        with open('wpair_all.jsonl', 'a') as f:
            f.write(json.dumps(rec) + '\n')
