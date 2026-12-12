"""Exact upgrade of cert_check.py: for every inclusion-minimal heavy set T (weight > 56 of 392 units)
find a separating Hermitian H with entries in Q(w):
    Tr H < 0,   l^dag H l > 0 for every eligible special line l,   B_a^dag H B_a positive definite for every
    eligible plane a^perp (B_a = exact basis of a^perp),
and verify these inequalities in exact rational arithmetic.  Then <H, X> >= 0 for every X in cone(Elig(T))
while <H, I> < 0, so no POVM excludes T; with the element classification this proves that every Bob POVM
excludes at most 56/392 = 1/7 of the certificate weight, i.e. the all-POVM fractional cover is >= 7."""
import json, time
from fractions import Fraction as Fr
import numpy as np
import cvxpy as cp
import zw
from zw import *

check_config()
lines, S = special_lines()
NL = len(lines)
vl = [tonp(v) / np.linalg.norm(tonp(v)) for v in lines]
ES = list(S) + [frozenset([r]) for r in range(NRAY)]
NE = len(ES)
# exact bases of planes a^perp: two independent vectors among cross(conj a, e_k)
E3 = [(ONE, ZERO, ZERO), (ZERO, ONE, ZERO), (ZERO, ZERO, ONE)]
PB = []
for a in RAYS:
    cand = [cross(vconj(a), e) for e in E3]
    cand = [c for c in cand if not iszerovec(c)]
    b0 = cand[0]
    b1 = [c for c in cand[1:] if not parallel(c, b0)][0]
    assert iszero(herm(a, b0)) and iszero(herm(a, b1))
    PB.append((b0, b1))
PBn = [np.column_stack([tonp(b0), tonp(b1)]) for (b0, b1) in PB]

d = json.load(open('cg_indep.json'))
y = np.array(d['y'])
sup = np.where(y > 1e-10)[0]
wt = np.round(56 * y[sup]).astype(int)
assert wt.sum() == 392
n = len(sup)
Kbits = [sum(1 << k for k in range(n) if killed_mask(s)[sup][k]) for s in ES]
full = (1 << n) - 1
def weight(T):
    return sum(int(wt[k]) for k in range(n) if (T >> k) & 1)
seen = {full}; frontier = [full]; heavy = []
while frontier:
    new = []
    for T in frontier:
        heavy.append(T)
        for e in range(NE):
            T2 = T & Kbits[e]
            if T2 != T and T2 not in seen and weight(T2) > 56:
                seen.add(T2); new.append(T2)
    frontier = new
minimal = [T for T in heavy if not any(((T & Kbits[e]) != T) and weight(T & Kbits[e]) > 56 for e in range(NE))]
print('heavy', len(heavy), 'minimal', len(minimal), flush=True)

SQ3 = np.sqrt(3.0)
def to_qw(z, den):
    """complex z -> (p, q) Fractions with z ~ p + q w"""
    q = Fr(round(2 * z.imag / SQ3 * den), den)
    p = Fr(round((z.real + float(q) / 2) * den), den)
    return (p, q)

def hform(H, v):
    """v^dag H v exactly, H 3x3 of Q(w) pairs, v of Z[w] pairs -> must be real; returns Fraction"""
    s = (Fr(0), Fr(0))
    for i in range(3):
        for j in range(3):
            s = add(s, mul(mul(conj(v[i]), H[i][j]), v[j]))
    # s = a + b w real => b = 0
    assert s[1] == 0, s
    return s[0]

def hpair(H, u, v):
    s = (Fr(0), Fr(0))
    for i in range(3):
        for j in range(3):
            s = add(s, mul(mul(conj(u[i]), H[i][j]), v[j]))
    return s

def absq(z):
    # |a + b w|^2 = a^2 - ab + b^2
    return z[0] * z[0] - z[0] * z[1] + z[1] * z[1]

def certify(T, den=10 ** 6):
    El = [e for e in range(NE) if (Kbits[e] & T) == T]
    L = [e for e in El if e < NL]
    P = [e - NL for e in El if e >= NL]
    H = cp.Variable((3, 3), hermitian=True)
    s = cp.Variable()
    cons = [cp.real(cp.trace(H)) == -1, cp.abs(H) <= 10]
    for l in L:
        cons.append(cp.real(vl[l].conj() @ H @ vl[l]) >= s)
    for a in P:
        B = PBn[a] / np.linalg.norm(PBn[a], axis=0)
        cons.append(B.conj().T @ H @ B - s * np.eye(2) >> 0)
    prob = cp.Problem(cp.Maximize(s), cons)
    prob.solve(solver=cp.CLARABEL)
    if prob.status not in ('optimal', 'optimal_inaccurate') or s.value is None or s.value <= 1e-7:
        return False, ('sdp', prob.status, None if s.value is None else float(s.value))
    Hn = H.value
    Hn = (Hn + Hn.conj().T) / 2
    Hq = [[None] * 3 for _ in range(3)]
    for i in range(3):
        Hq[i][i] = (Fr(round(Hn[i, i].real * den), den), Fr(0))
        for j in range(i + 1, 3):
            Hq[i][j] = to_qw(Hn[i, j], den)
            Hq[j][i] = conj(Hq[i][j])
    tr = Hq[0][0][0] + Hq[1][1][0] + Hq[2][2][0]
    if not tr < 0:
        return False, ('trace', float(tr))
    minl = None
    for l in L:
        val = hform(Hq, lines[l])
        if not val > 0:
            return False, ('line', l, float(val))
        nv = hform([[(Fr(int(i == j)), Fr(0)) for j in range(3)] for i in range(3)], lines[l])
        r = val / nv
        minl = r if minl is None or r < minl else minl
    for a in P:
        b0, b1 = PB[a]
        c00 = hform(Hq, b0); c11 = hform(Hq, b1); c01 = hpair(Hq, b0, b1)
        det = c00 * c11 - absq(c01)
        if not (c00 > 0 and c11 > 0 and det > 0):
            return False, ('plane', a, float(c00), float(c11), float(det))
    return True, (float(tr), float(s.value), None if minl is None else float(minl), len(L), len(P))

t0 = time.time()
fails = []; margins = []
for i, T in enumerate(minimal):
    ok, info = certify(T)
    if not ok:
        fails.append((T, info))
    else:
        margins.append(info[1])
    if i % 250 == 0:
        print(i, 'fails', len(fails), 'min sdp margin', min(margins) if margins else None, 't %.0f' % (time.time() - t0), flush=True)
out = {'n_heavy': len(heavy), 'n_minimal': len(minimal), 'n_exact_certified': len(minimal) - len(fails),
       'n_fail': len(fails), 'fails': [(bin(T), str(info)) for T, info in fails[:20]],
       'min_sdp_margin': min(margins) if margins else None, 'weights_units_1_56': wt.tolist(),
       'support_words': [WORDS[i].tolist() for i in sup]}
print({k: v for k, v in out.items() if k not in ('support_words',)})
json.dump(out, open('exact_cert.json', 'w'), indent=1, default=str)
