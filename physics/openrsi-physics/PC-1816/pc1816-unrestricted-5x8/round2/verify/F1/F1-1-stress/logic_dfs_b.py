#!/usr/bin/env python3
"""Independent check of the gf_bb5 search logic with a DIFFERENT algorithm:
binary DFS over generators (VARIANT B: max-cut branching and non-orbital forcing,
no orbital branching), with symmetry used only to fix one word: any T with mu(T) > 1
contains a support word, which a symmetry maps to one of the 4 orbit
representatives r, so WLOG r in T (generators missing r are excluded).
Oracle: E is 'covered' iff E is contained in h(F) for a recorded missing set F
and a symmetry h of the independently rebuilt 72-element group.  (The recorded
sets were all certified separately by dualcert.py.)
Claim checked: every T inside Q with mu(T)*2088 >= THR has elig(T) covered.
Usage: logic_dfs.py NOMEET.jsonl THR OUT.json [minutes]"""
import json, sys, time
import numpy as np
from fractions import Fraction
from indep import Conf
from logic_milp import group


def main():
    nm, THR, out = sys.argv[1], int(sys.argv[2]), sys.argv[3]
    minutes = float(sys.argv[4]) if len(sys.argv) > 4 else 20
    t0 = time.time()
    C = Conf()
    mp, d = C.map_track_generators()
    Gp = group(C)
    ng = C.ng
    muF = {C.widx[tuple(r['word_(std,b0..b5)'])]: Fraction(r['weight']) for r in d['weights']}
    Q = sorted(muF)
    muI = np.array([int(muF[w] * 2088) for w in Q], dtype=np.int64)
    assert muI.sum() == 7 * 2088
    hitQ = C.hit[:, Q]
    # recorded sets as bool arrays -> packed (n,2) uint64
    Fb = []
    for l in open(nm):
        r = json.loads(l)
        b = np.zeros(128, dtype=bool)
        for g in r['gens']:
            b[mp[g]] = True
        Fb.append(b)
    Fb = np.array(Fb)

    def pack(B):                      # (k,128) bool -> (k,2) uint64
        return np.packbits(B, axis=1, bitorder='little').view(np.uint64)
    Fp = pack(Fb)
    nF0, nF1 = ~Fp[:, 0], ~Fp[:, 1]
    INV = np.array([np.argsort(gp) for _, gp in Gp])          # INV[h][g'] = g with gp[g] = g'
    # image of E under h^{-1}: bit g set iff gp[h][g] in E  -> Eimg[h, g] = E[gp[h][g]]
    GP = np.array([gp for _, gp in Gp])                         # (72, 111)
    stats = {'nodes': 0, 'oracle': 0, 'pruned_bound': 0, 'pruned_covered': 0, 'leaves': 0, 'uncovered': []}

    def covered(Ebool):
        stats['oracle'] += 1
        imgs = np.zeros((len(Gp), 128), dtype=bool)
        imgs[:, :ng] = Ebool[GP]                                # h^{-1}(E) for every h
        P = pack(imgs)
        bad = (P[:, None, 0] & nF0[None, :]) | (P[:, None, 1] & nF1[None, :])
        return bool((bad == 0).any())

    reps = [(0, 0, 0, 0, 0, 1, 1), (0, 0, 0, 0, 1, 1, 1), (0, 0, 0, 0, 1, 1, 2), (0, 0, 0, 1, 0, 1, 1)]
    timed_out = False
    for rep in reps:
        r = C.widx[rep]
        j = Q.index(r)
        E0 = hitQ[:, j].copy()                                  # generators hitting r
        stack = [(np.zeros(ng, dtype=bool), E0)]
        while stack:
            K, E = stack.pop()
            TK = np.ones(len(Q), dtype=bool)
            for g in np.nonzero(K)[0]:
                TK &= hitQ[g]
            b = int(muI[TK].sum())
            if b < THR:
                stats['pruned_bound'] += 1
                continue
            if covered(E):
                stats['pruned_covered'] += 1
                continue
            # forcing (non-orbital): if E minus g is covered, g must be eligible
            changed = True
            while changed and b >= THR:
                changed = False
                for g in np.nonzero(E & ~K)[0]:
                    if not (~hitQ[g] & TK).any():
                        continue
                    E1 = E.copy(); E1[g] = False
                    if covered(E1):
                        K = K.copy(); K[g] = True; TK = TK & hitQ[g]; stats['forced'] = stats.get('forced', 0) + 1
                        b = int(muI[TK].sum()); changed = True
                        if b < THR:
                            break
            if b < THR:
                stats['pruned_bound'] += 1
                continue
            stats['nodes'] += 1
            free = np.nonzero(E & ~K)[0]
            useful = [g for g in free if (~hitQ[g] & TK).any()]
            if useful:
                cuts = [int(muI[TK & ~hitQ[g]].sum()) for g in useful]
                useful = [useful[int(np.argmax(cuts))]]
            if not useful:
                stats['leaves'] += 1
                elig = hitQ[:, TK].all(axis=1)
                if not covered(elig):
                    stats['uncovered'].append({'rep': rep, 'weight_x2088': b, 'T': [C.words[Q[i]] for i in np.nonzero(TK)[0]],
                                               'elig': [int(g) for g in np.nonzero(elig)[0]]})
                    print('UNCOVERED leaf weight %d/2088' % b, flush=True)
                continue
            g = useful[0]
            K1 = K.copy(); K1[g] = True
            E2 = E.copy(); E2[g] = False
            stack.append((K, E2))
            stack.append((K1, E))
            if stats['nodes'] % 5000 == 0:
                print(rep, stats['nodes'], len(stack), stats['oracle'], round(time.time() - t0, 1), flush=True)
            if time.time() - t0 > minutes * 60:
                timed_out = True
                break
        print('rep', rep, 'done' if not timed_out else 'TIMEOUT', {k: v for k, v in stats.items() if k != 'uncovered'}, round(time.time() - t0, 1), flush=True)
        if timed_out:
            break
    res = {'nomeet_file': nm, 'THR_over_2088': THR, 'complete': not timed_out, 'n_uncovered': len(stats['uncovered']),
           'uncovered_first': stats['uncovered'][:20], 'stats': {k: v for k, v in stats.items() if k != 'uncovered'},
           'time': round(time.time() - t0, 1)}
    json.dump(res, open(out, 'w'), indent=1)
    print(json.dumps({k: v for k, v in res.items() if k != 'uncovered_first'}), flush=True)


if __name__ == '__main__':
    main()
