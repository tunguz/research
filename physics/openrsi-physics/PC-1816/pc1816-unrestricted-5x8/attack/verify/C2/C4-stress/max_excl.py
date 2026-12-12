#!/usr/bin/env python3
"""C4 stress (verifier): exact (modulo SDP numerics) maximum single-POVM-
excludable subset of the track's stored survivor sets S where the track's
word-level branch and bound hit its node limit (bb_complete = False).

Method: enumerate the closed generator sets E = E(T(E)), T(E) = {w in S :
elig(w) contains E}, top-down from singletons; E is feasible iff the identity
lies in the cone of the generators in E (povm_check.Cone.feasible, read-only
import).  Infeasible closed sets are not extended (extensions only shrink E).
The maximum |T(E)| over feasible closed E is the maximum excludable subset.
A visit cap is logged; 'complete' is False if it is hit."""
import json, os, sys, time, warnings
warnings.filterwarnings('ignore')
HERE = os.path.dirname(os.path.abspath(__file__))
SURV = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/povm/survivors'
sys.path.insert(0, SURV)


def max_excludable(C, cone, S, cap=60000, tlimit=400):
    ng = len(cone.masks)
    allE = (1 << ng) - 1
    elig = {}
    for w in S:
        e = 0
        for g, m in enumerate(cone.masks):
            if (m >> w) & 1:
                e |= 1 << g
        elig[w] = e
    def T_of(E):
        return [w for w in S if (elig[w] & E) == E]
    def clo(Tw):
        E = allE
        for w in Tw:
            E &= elig[w]
        return E
    visited = set(); best = 0; bestT = None
    stack = [elig[w] for w in S]
    t0 = time.time(); complete = True
    while stack:
        if len(visited) >= cap or time.time() - t0 > tlimit:
            complete = False; break
        E = stack.pop()
        if E in visited or E == 0:
            continue
        visited.add(E)
        if not cone.feasible(E):
            continue
        T = T_of(E)
        if len(T) > best:
            best, bestT = len(T), T
        Ts = set(T)
        for u in S:
            if u in Ts:
                continue
            E2 = E & elig[u]
            if E2 == 0:
                continue
            E2c = clo(T_of(E2))
            if E2c and E2c not in visited:
                stack.append(E2c)
    return best, bestT, len(visited), complete, time.time() - t0


def main():
    from common import alice_from
    from evaluator import Config
    import povm_check as PC
    stored = [json.loads(l) for l in open(os.path.join(SURV, 'results', 'completion_e57_six.jsonl'))]
    out = []
    fn = os.path.join(HERE, 'results', 'max_excl.json')
    prio = [[0, 10, 11, 13, 18, 21], [1, 4, 10, 13, 18, 21], [0, 10, 11, 12, 16, 19]]
    stored = sorted([r for r in stored if r['idx'] in prio], key=lambda r: prio.index(r['idx']))
    for r in stored:
        if r.get('min_real') != 9:
            continue
        rows = [(i, p) for i, p in enumerate(r['partial']) if not p['bb_complete']]
        if not rows:
            continue
        C = Config(alice_from('e57', r['idx']))
        cone = PC.Cone(C)
        seenS = {}
        for i, p in rows:
            key = tuple(sorted(p['S']))
            if key in seenS:
                res = dict(seenS[key]); res['cover'] = i; res['duplicate_of_cover'] = seenS[key]['cover']
            else:
                best, bestT, nvis, comp, dt = max_excludable(C, cone, p['S'], tlimit=float(os.environ.get('TL', '120')))
                res = {'idx': r['idx'], 'cover': i, 'surv': len(p['S']), 'reported_largest': p['largest_excludable'],
                       'exact_max': best, 'complete': comp, 'closed_sets_visited': nvis, 'time': dt,
                       'ratio': best / len(p['S']), 'witness_T': bestT}
                seenS[key] = res
            out.append(res)
            print(json.dumps({k: v for k, v in res.items() if k != 'witness_T'}), flush=True)
            json.dump(out, open(fn, 'w'), indent=1)


if __name__ == '__main__':
    main()
