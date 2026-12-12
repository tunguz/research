"""EXACT feasibility at I of the 72 two-word master columns not settled by special
lines alone: numerical decomposition over the column's generators (special lines
hitting both words, planes of common rays), rank-one terms rationalised in Q(w),
identity I = sum c v v^dag/|v|^2 checked exactly, each v orthogonal to a ray of
both words (exact).  Completes the exact upper bound 43.5 (with step15)."""
import os, sys, json
from fractions import Fraction as Fr
for v in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','VECLIB_MAXIMUM_THREADS'): os.environ[v]='1'
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import numpy as np, cvxpy as cp
import warnings; warnings.filterwarnings('ignore')
import n3lib as L
import verify_exact_n3 as VX
om = np.exp(2j*np.pi/3)
af, ae = L.config_exact(); gen = L.Gen(ae)
s15 = json.load(open(os.path.join(HERE, 'step15_exact_upper.json')))
srays = [[(Fr(t[0]), Fr(t[1])) for t in r] for B in ae for r in B]
def word_rays(w): return [srays[3*x + o] for x, o in enumerate(gen.words[w])]
def ratq(z, den):
    q = z.imag / om.imag; p = z.real - q*om.real
    return (Fr(p).limit_denominator(den), Fr(q).limit_denominator(den))
nok, fails, certs = 0, [], {}
for ch in s15['not_certified']:
    c = int(ch, 16)
    ws = [i for i in range(gen.nw) if (c >> i) & 1]
    E = 0
    for g, mk in enumerate(gen.masks):
        if (mk & c) == c: E |= 1 << g
    Ls = [g for g in range(gen.nl) if (E >> g) & 1]; Ps = [g - gen.nl for g in range(gen.nl, len(gen.masks)) if (E >> g) & 1]
    cc = cp.Variable(len(Ls), nonneg=True) if Ls else None
    Ys = [cp.Variable((2,2), hermitian=True) for _ in Ps]
    expr = 0
    if Ls: expr = expr + sum(cc[k] * np.outer(gen.lines[g], gen.lines[g].conj()) for k, g in enumerate(Ls))
    for Y, p in zip(Ys, Ps): expr = expr + gen.planes[p] @ Y @ gen.planes[p].conj().T
    obj = sum(cp.real(cp.trace(Y)) for Y in Ys) if Ys else 0
    cp.Problem(cp.Minimize(obj), [expr == np.eye(3)] + [Y >> 0 for Y in Ys]).solve(solver=cp.CLARABEL)
    terms = []
    okc = True
    if Ls:
        for k, g in enumerate(Ls):
            if cc.value[k] > 1e-7:
                terms.append((gen.lines_e[g], cc.value[k]))   # normalised line, weight c
    for Y, p in zip(Ys, Ps):
        ev, V = np.linalg.eigh(Y.value)
        if ev[-1] < 1e-7: continue
        if ev[0] > 1e-6: okc = False; break
        v = gen.planes[p] @ V[:, -1]; k = int(np.argmax(np.abs(v))); v = v / v[k]
        terms.append(([ratq(z, 300) for z in v], ev[-1]))
    if not okc: fails.append((ch, 'rank2')); continue
    # exact: rationalise weights, check orthogonality to both words and the identity
    good = False
    for den in (36, 72, 144, 288, 1000):
        M = [[VX.Z0]*3 for _ in range(3)]
        ex_terms = []
        valid = True
        for v, wgt in terms:
            vq = [(Fr(t[0]), Fr(t[1])) for t in v]
            if not all(any(VX.inner(a, vq) == VX.Z0 for a in word_rays(w)) for w in ws): valid = False; break
            cq = Fr(wgt).limit_denominator(den)
            n2 = VX.norm2(vq)
            for i in range(3):
                for j in range(3):
                    z = VX.mul(vq[i], VX.cj(vq[j])); M[i][j] = VX.add(M[i][j], (cq*z[0]/n2, cq*z[1]/n2))
            ex_terms.append(([[str(t[0]), str(t[1])] for t in vq], str(cq)))
        if valid and all(M[i][j] == (VX.ONE if i == j else VX.Z0) for i in range(3) for j in range(3)):
            good = True; break
    if good: nok += 1; certs[ch] = ex_terms
    else: fails.append((ch, 'identity'))
out = {'n': len(s15['not_certified']), 'exact_ok': nok, 'fails': fails[:10], 'n_fail': len(fails),
       'all_495_columns_exactly_feasible': nok == len(s15['not_certified']), 'certs': certs}
json.dump(out, open(os.path.join(HERE, 'step16b_exact_pairs_cols_minplane.json'), 'w'), indent=1)
print(json.dumps({k: out[k] for k in ('n', 'exact_ok', 'n_fail', 'all_495_columns_exactly_feasible', 'fails')}))
