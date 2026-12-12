#!/usr/bin/env python3
"""Independent check of the SEARCH LOGIC of gf_bb5 (different algorithm: MILP with
lazy cuts, no orbital branching), given the recorded missing sets.

Claim checked: every word set T inside the weight support Q with
mu(T)*2088 >= THR has elig(T) contained in h(F) for some recorded missing set F
and some symmetry h (own rebuild of the 72-element monomial group).
MILP: y_w (w in Q), x_g; x_g + y_w <= 1 when g misses w; sum mu y >= THR;
cuts  sum_{g not in hF} x_g >= 1.  Lazy: solve, compute elig(T) exactly, find
covering images, add their cuts (all 72 images of each), repeat.
THR = 2089 (weight > 1) is the claim; THR = 2088 is a control (weight-1 sets
must exist and must NOT be covered).
Usage: logic_milp.py NOMEET.jsonl THR OUT.json [minutes]"""
import itertools, json, sys, time
import numpy as np
from fractions import Fraction
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy import sparse
from indep import Conf, LAND, same


def group(C):
    z6 = [np.exp(2j * np.pi * k / 6) for k in range(6)]
    R = C.rays

    def rid(v):
        c = [s for s, a in enumerate(R) if same(a, v)]
        return c[0] if len(c) == 1 else None
    out, seen = [], set()
    for P in itertools.permutations(range(3)):
        Pm = np.eye(3)[list(P)]
        for a in range(6):
            for b in range(6):
                U = Pm @ np.diag([1, z6[a], z6[b]])
                for cj in (False, True):
                    img = [rid(U @ (np.conj(r) if cj else r)) for r in R]
                    if None in img:
                        continue
                    xm = {}
                    ok = all(xm.setdefault(s // 3, t // 3) == t // 3 for s, t in enumerate(img))
                    if not ok or len(set(xm.values())) != 7:
                        continue
                    wp = np.array([C.widx[tuple(img[3 * x + o] % 3 for x, o in
                                                sorted(enumerate(w), key=lambda xo: img[3 * xo[0] + xo[1]] // 3))]
                                   for w in C.words])
                    key = tuple(wp)
                    if key in seen:
                        continue
                    seen.add(key)
                    gp = []
                    for v in C.lines:
                        v2 = U @ (np.conj(v) if cj else v)
                        c = [h for h in range(C.nl) if same(C.lines[h], v2)]
                        assert len(c) == 1
                        gp.append(c[0])
                    gp += [C.nl + t for t in img]
                    out.append((wp, gp))
    return out


def main():
    nm, THR, out = sys.argv[1], int(sys.argv[2]), sys.argv[3]
    minutes = float(sys.argv[4]) if len(sys.argv) > 4 else 20
    t0 = time.time()
    C = Conf()
    mp, d = C.map_track_generators()
    Gp = group(C)
    print('group order', len(Gp), flush=True)
    # equivariance of the masks
    for wp, gp in Gp:
        for g in range(C.ng):
            assert (C.hit[gp[g]][wp] == C.hit[g]).all()
    muF = {}
    for r in d['weights']:
        muF[C.widx[tuple(r['word_(std,b0..b5)'])]] = Fraction(r['weight'])
    L = 2088
    Q = sorted(muF)
    muI = np.array([int(muF[w] * L) for w in Q])
    assert all(muF[w] * L == int(muF[w] * L) for w in Q) and muI.sum() == 7 * L
    for wp, gp in Gp:
        assert all(muF.get(int(wp[w])) == muF[w] for w in Q)
    nQ = len(Q)
    hitQ = C.hit[:, Q]                  # ng x nQ
    # recorded missing sets -> my indices -> all images (as python ints)
    fam = set()
    for l in open(nm):
        r = json.loads(l)
        E = [mp[g] for g in r['gens']]
        for wp, gp in Gp:
            m = 0
            for g in E:
                m |= 1 << gp[g]
            fam.add(m)
    fam = list(fam)
    print('recorded sets with images', len(fam), round(time.time() - t0, 1), flush=True)
    famarr = np.array([[m & ((1 << 64) - 1), m >> 64] for m in fam], dtype=np.uint64)
    sizes = np.array([bin(m).count('1') for m in fam])
    ng = C.ng
    nx = nQ + ng
    # base constraints
    rows, cols, vals, lo, hi = [], [], [], [], []
    r = 0
    for g in range(ng):
        for j in range(nQ):
            if not hitQ[g, j]:
                rows += [r, r]; cols += [j, nQ + g]; vals += [1, 1]; lo.append(-np.inf); hi.append(1); r += 1
    for j in range(nQ):
        rows.append(r); cols.append(j); vals.append(int(muI[j]))
    lo.append(THR); hi.append(np.inf); r += 1
    base = (rows, cols, vals, lo, hi, r)
    cuts = []           # list of python-int masks hF
    cutset = set()
    c = np.zeros(nx); c[:nQ] = -muI
    it = 0
    status = 'running'
    found = []
    while True:
        it += 1
        rows, cols, vals, lo, hi, r = [list(base[0]), list(base[1]), list(base[2]), list(base[3]), list(base[4]), base[5]]
        for m in cuts:
            for g in range(ng):
                if not (m >> g) & 1:
                    rows.append(r); cols.append(nQ + g); vals.append(1)
            lo.append(1); hi.append(np.inf); r += 1
        A = sparse.csr_matrix((vals, (rows, cols)), shape=(r, nx))
        res = milp(c, constraints=LinearConstraint(A, lo, hi), integrality=np.ones(nx), bounds=Bounds(0, 1),
                   options={'time_limit': max(10.0, minutes * 60 - (time.time() - t0))})
        if res.status == 2 or (res.x is None and res.status != 1):
            status = 'infeasible'      # no T with weight >= THR outside the recorded family
            break
        if res.x is None:
            status = 'milp_timeout'
            break
        y = res.x[:nQ] > 0.5
        wT = int(muI[y].sum())
        # elig(T) exactly
        elig = 0
        for g in range(ng):
            if hitQ[g, y].all():
                elig |= 1 << g
        e0, e1 = np.uint64(elig & ((1 << 64) - 1)), np.uint64(elig >> 64)
        cov = np.nonzero(((e0 & ~famarr[:, 0]) | (e1 & ~famarr[:, 1])) == 0)[0]
        if len(cov) == 0:
            found.append({'T_words': [C.words[Q[j]] for j in np.nonzero(y)[0]], 'weight_x2088': wT,
                          'elig_gens': [g for g in range(ng) if (elig >> g) & 1]})
            print('UNCOVERED set: weight %d/2088, |T| %d, |elig| %d' % (wT, int(y.sum()), bin(elig).count('1')), flush=True)
            status = 'uncovered_found'
            break
        # add the largest covering images and all their group images
        pick = cov[np.argsort(-sizes[cov])[:3]]
        for k in pick:
            m = fam[k]
            for wp, gp in Gp:
                mm = 0
                for g in range(ng):
                    if (m >> g) & 1:
                        mm |= 1 << gp[g]
                if mm not in cutset:
                    cutset.add(mm); cuts.append(mm)
        if it % 10 == 0:
            print('it', it, 'cuts', len(cuts), 'last weight', wT, 'covering', len(cov), round(time.time() - t0, 1), flush=True)
        if time.time() - t0 > minutes * 60:
            status = 'timeout'
            break
    resd = {'nomeet_file': nm, 'THR_over_2088': THR, 'status': status, 'iterations': it, 'n_cuts': len(cuts),
            'found': found, 'time': round(time.time() - t0, 1), 'group_order': len(Gp)}
    json.dump(resd, open(out, 'w'), indent=1)
    print(json.dumps({k: v for k, v in resd.items() if k != 'found'}), flush=True)


if __name__ == '__main__':
    main()
