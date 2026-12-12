"""Positive control: fractional POVM cover at G = I by column generation with the
verifier's own generators (exact Eisenstein masks) and distance-SOCP pricing
(accept d(E) <= 1e-6).  Cabello's 5 bases must give 9.  NUMERICAL.
Usage: step5_control_cg.py cabello|target  [seconds]"""
import os, sys, json, time
for v in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','VECLIB_MAXIMUM_THREADS'): os.environ[v]='1'
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import numpy as np
import highspy
import n3lib as L

def lp_ipm(cols, nb):
    starts, index = [0], []
    for mk in cols:
        x = mk
        while x:
            low = x & -x; index.append(low.bit_length() - 1); x ^= low
        starts.append(len(index))
    h = highspy.Highs(); h.setOptionValue('output_flag', False)
    h.setOptionValue('solver', 'ipm'); h.setOptionValue('run_crossover', 'off')
    lp = highspy.HighsLp(); n = len(cols)
    lp.num_col_ = n; lp.num_row_ = nb
    lp.col_cost_ = np.ones(n); lp.col_lower_ = np.zeros(n); lp.col_upper_ = np.full(n, highspy.kHighsInf)
    lp.row_lower_ = np.ones(nb); lp.row_upper_ = np.full(nb, highspy.kHighsInf)
    lp.a_matrix_.format_ = highspy.MatrixFormat.kColwise
    lp.a_matrix_.start_ = np.array(starts, dtype=np.int32); lp.a_matrix_.index_ = np.array(index, dtype=np.int32)
    lp.a_matrix_.value_ = np.ones(len(index))
    h.passModel(lp); h.run()
    return h.getInfo().objective_function_value, np.maximum(np.array(h.getSolution().row_dual), 0)

def maximal(cols):
    cs = sorted(set(cols), key=lambda c: -bin(c).count('1')); out = []
    for c in cs:
        if not any((c | o) == o for o in out): out.append(c)
    return out

def price(gen, D, mu, eps, lower, deadline, maxcollect=30):
    words = [int(i) for i in np.argsort(-mu) if mu[i] > 1e-9]
    elig = {w: gen.elig(w) for w in words}
    best = [lower, None]; heavy = []; nodes = 0
    stack = [(0, 0.0, (1 << len(gen.masks)) - 1)]
    complete = True
    while stack:
        pos, wT, E = stack.pop(); nodes += 1
        if time.time() > deadline: complete = False; break
        rest = sum(mu[w] for w in words[pos:] if E & elig[w])
        if wT + rest <= best[0] + 1e-12: continue
        ch = []
        for q in range(pos, len(words)):
            w = words[q]; E2 = E & elig[w]
            if E2 == 0: continue
            if D.d(E2)[0] > eps: continue
            wT2 = wT + mu[w]
            if wT2 > lower: heavy.append((wT2, E2))
            if wT2 > best[0]: best[0], best[1] = wT2, E2
            ch.append((q + 1, wT2, E2))
        stack.extend(reversed(ch))
    heavy.sort(key=lambda t: -t[0])
    return best[0], best[1], [E for _, E in heavy[:maxcollect]], nodes, complete

if __name__ == '__main__':
    which = sys.argv[1]; secs = float(sys.argv[2]) if len(sys.argv) > 2 else 900
    per = float(sys.argv[3]) if len(sys.argv) > 3 else 15
    w1, w2, one, mone, z = (0, 1), (-1, -1), (1, 0), (-1, 0), (0, 0)
    neg = lambda t: (-t[0], -t[1])
    F = [[one, w1, w2], [one, one, one], [w2, w1, one]]
    def flip(v, k): v = list(v); v[k] = neg(v[k]); return v
    std = [[one, z, z], [z, one, z], [z, z, one]]
    if which == 'cabello':
        alice_e = [std, F, [flip(c, 2) for c in F], [flip(c, 1) for c in F], [flip(c, 0) for c in F]]
    else:   # 'fourier7': standard basis + diag(1,1,z^b) F, z = exp(2 pi i/6), b = 0..5 (track C3)
        Fc = [[one, one, one], [one, w1, w2], [one, w2, w1]]
        alice_e = [std] + [[[c[0], c[1], L.emul(L.W6[b], c[2])] for c in Fc] for b in range(6)]
    gen = L.Gen(alice_e)
    D = L.Dist(gen)
    nb = gen.nw
    t0 = time.time()
    cols = [1 << i for i in range(nb)]
    hist = []
    res = None
    while time.time() - t0 < secs:
        val, mu = lp_ipm(cols, nb)
        best, bestE, heavyE, nodes, complete = price(gen, D, mu, 1e-6, 1 + 1e-7, min(t0 + secs, time.time() + per))
        rec = {'lp': val, 'best': best, 'sum_mu': float(mu.sum()), 'farley': float(mu.sum() / max(1, best)) if complete else None,
               'nodes': nodes, 'complete': complete, 'ncols': len(cols), 't': round(time.time() - t0, 1)}
        hist.append(rec); print(json.dumps(rec), flush=True)
        if complete and bestE is None:
            res = {'converged': True, 'lp': val, 'sum_mu': float(mu.sum())}; break
        if not heavyE and not complete:
            per *= 2
            continue
        cols = maximal(cols + [gen.closure(E) for E in heavyE])
    out = {'config': which, 'n_words': nb, 'n_lines': gen.nl, 'result': res, 'hist': hist, 'nsolve': D.nsolve, 'label': 'numerical'}
    json.dump(out, open(os.path.join(HERE, 'step5_control_%s.json' % which), 'w'), indent=1)
    print(json.dumps({'config': which, 'result': res}))
