"""NUMERICAL strengthening test (beyond the claim): is there ANY shared state
(any PSD G, tr G = 3) at which (i) every word in a sample Omega is excludable
(a superset W' of W) and (ii) some pair of the 7 clique words is jointly
excludable by one POVM?  If infeasible for all 21 pairs, the 7 words stay
pairwise incompatible on all of W, so >= 7 Bob settings are needed at every
state for which a perfect game exists with these Alice bases.
K_w (single word) = sum of PSD(a^perp) over the word's 7 rays (lines hitting w
are contained in those cones)."""
import itertools, json, sys, time, random
import numpy as np
import cvxpy as cp
import geom as g

def Vperp(a):
    _, _, vh = np.linalg.svd(np.conj(a)[None, :])
    return np.array([vh[1].conj(), vh[2].conj()]).T

VP = [Vperp(a) for a in g.RAYS_N]

def run(pair, Omega, solver=cp.CLARABEL):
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
    prob.solve(solver=solver)
    return prob.status, (None if G.value is None else np.linalg.eigvalsh(G.value) / 3)

if __name__ == '__main__':
    nOm = int(sys.argv[1])
    cl = json.load(open('clique_result.json'))['clique']
    random.seed(0)
    Omega = sorted(set(random.sample(range(len(g.WORDS)), nOm)))
    out = {'n_omega': len(Omega), 'pairs': []}
    t0 = time.time()
    for u, v in itertools.combinations(cl, 2):
        st, ev = run((u, v), Omega)
        out['pairs'].append({'pair': [g.WORDS[u], g.WORDS[v]], 'status': st, 'eig_G_over3': None if ev is None else ev.tolist()})
        print(g.WORDS[u], g.WORDS[v], st, None if ev is None else np.round(ev, 4), '%.0fs' % (time.time() - t0), flush=True)
        json.dump(out, open('wpair_result_%d.json' % nOm, 'w'), indent=1)
