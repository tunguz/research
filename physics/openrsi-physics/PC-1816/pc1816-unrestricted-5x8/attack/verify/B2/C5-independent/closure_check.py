#!/usr/bin/env python3
"""Independent metric-power closure (verifier C5-independent).  Standard library only; written
from scratch, shares no code with the track's engine (B1) or checkers.

Statement refuted for an edge set E on Alice outcomes (x, i), x in range(P), i in range(3):
  there exist a Hermitian positive-definite 3x3 K and nonzero X_{x,i} in C^3 with
     X_{x,i}^* K X_{x,j} = 0 (i != j)  and  X_u^* X_v = 0 for (u, v) in E.
No distinct-ray assumption: vectors of different settings may coincide.

Derivation system (each rule is valid for every PD Hermitian K):
  * proportionality classes with K-power offsets (weighted union-find): v || K^o r(v);
  * a REL fact u^* K^m v = 0 lifts to the class pair (A, B) as r_A^* K^(o_u+m+o_v) r_B = 0;
  * contradiction: a class-level REL(A, A, n) (r^* K^n r > 0 for r != 0);
  * eigen classes (r || K^k r with k != 0, i.e. r an eigenvector of K): REL with any exponent
    holds iff it holds with one exponent (a window of exponents is used: sound, maybe incomplete);
  * perp: classes A, D and distinct classes B, C with some REL(B, C, r) (so r_B and K^j r_C are
    independent for every j), REL(A,B,m), REL(A,C,m+j), REL(D,B,p), REL(D,C,p+j)
    => K^m r_A || K^p r_D (both lie on the line orthogonal to r_B, K^j r_C)
    => r_A || K^(p-m) r_D  (A == D with p != m makes A an eigen class).
usage: closure_check.py  (paths are hard-wired below; writes closure_results.json)
"""
import itertools
import json
import os
import sys
import time
from collections import defaultdict

W = 10   # exponent window used for eigen classes


class Contradiction(Exception):
    pass


def closure(P, edges, max_rounds=60):
    verts = [(x, i) for x in range(P) for i in range(3)]
    base = []
    for x in range(P):
        for i, j in itertools.combinations(range(3), 2):
            base.append(((x, i), (x, j), 1))
    for u, v in edges:
        u, v = tuple(u), tuple(v)
        assert u[0] != v[0], 'edge inside a setting'
        base.append((u, v, 0))
    parent = {v: v for v in verts}
    off = {v: 0 for v in verts}
    eigen = set()
    stats = {'merges': 0, 'eigen': 0, 'rounds': 0}

    def find(v):
        o = 0
        path = []
        while parent[v] != v:
            path.append(v)
            o += off[v]
            v = parent[v]
        root = v
        # path compression
        acc = o
        for w in path:
            ow = off[w]
            parent[w] = root
            off[w] = acc
            acc -= ow
        return root, o

    def union(a, d, k):
        """a || K^k d"""
        ra, oa = find(a)
        rd, od = find(d)
        e = k + od - oa              # ra || K^e rd
        if ra == rd:
            if e != 0 and ra not in eigen:
                eigen.add(ra)
                stats['eigen'] += 1
                return True
            return False
        parent[ra] = rd
        off[ra] = e
        if ra in eigen or rd in eigen:
            eigen.discard(ra)
            if rd not in eigen:
                eigen.add(rd)
        stats['merges'] += 1
        return True

    for rnd in range(max_rounds):
        stats['rounds'] = rnd + 1
        rel = defaultdict(set)
        for u, v, m in base:
            A, oa = find(u)
            B, ob = find(v)
            if A == B:
                return True, stats, f'self-orthogonality in class of {A} (round {rnd})'
            n = oa + m + ob
            if A in eigen or B in eigen:
                rng = range(-W, W + 1)
                rel[(A, B)].update(rng)
                rel[(B, A)].update(rng)
            else:
                rel[(A, B)].add(n)
                rel[(B, A)].add(n)
        roots = sorted({find(v)[0] for v in verts})
        changed = False
        derived = []
        for B in roots:
            for C in roots:
                if B == C or not rel.get((B, C)):
                    continue
                Jm = {}
                for A in roots:
                    if A in (B, C):
                        continue
                    SAB, SAC = rel.get((A, B)), rel.get((A, C))
                    if not SAB or not SAC:
                        continue
                    d = defaultdict(set)
                    for m in SAB:
                        for c in SAC:
                            d[c - m].add(m)
                    Jm[A] = d
                for A, D in itertools.product(list(Jm), repeat=2):
                    dA, dD = Jm[A], Jm[D]
                    for j in set(dA) & set(dD):
                        for m in dA[j]:
                            for p in dD[j]:
                                if A == D and p == m:
                                    continue
                                derived.append((A, D, p - m))
        for A, D, k in derived:
            if union(A, D, k):
                changed = True
        if not changed:
            return False, stats, 'closure saturated without contradiction'
    return False, stats, 'round limit'


def main():
    HERE = os.path.dirname(os.path.abspath(__file__))
    TR = os.path.abspath(os.path.join(HERE, '..', '..', '..', 'exact', 'cegar4x11'))
    runs = [('main_cadical195', os.path.join(TR, 'state_fresh.json'))]
    for n in ('rep_glucose4_snone', 'rep_cadical195_s1', 'rep_maplechrono_s2', 'rep_minisat22_s3'):
        runs.append((n, os.path.join(TR, 'runs', n, 'state.json')))
    out = {'W': W, 'runs': {}}
    tot_cand = tot_cand_ok = tot_core = tot_core_ok = 0
    t0 = time.time()
    for name, path in runs:
        st = json.load(open(path))
        P = st['P']
        rr = {'state': os.path.relpath(path, HERE), 'solver': st.get('solver'), 'phase_seed': st.get('phase_seed'),
              'result': st.get('result'), 'n_cores': len(st['cores']), 'n_log': len(st['log']),
              'n_provisional': len(st.get('provisional', [])), 'n_realizable': len(st.get('realizable', [])),
              'candidates_refuted': 0, 'cores_refuted': 0, 'core_subset_of_candidate': 0,
              'first_attempt_comb_filter': 0, 'how_comb_filter': 0, 'non_comb_core_methods': 0,
              'distinct_ray_cores': 0, 'failures': []}
        # log entries <-> cores
        its = [e['it'] for e in st['log']]
        rr['log_its_are_0..n-1'] = its == list(range(len(its)))
        for e in st['log']:
            S = [(tuple(u), tuple(v)) for u, v in e['candidate']]
            ok, stats, why = closure(P, S)
            tot_cand += 1
            if ok:
                rr['candidates_refuted'] += 1
                tot_cand_ok += 1
            else:
                rr['failures'].append({'it': e['it'], 'what': 'candidate', 'why': why})
            if e['attempts'] and e['attempts'][0][0] == 'combinatorial filter on candidate':
                rr['first_attempt_comb_filter'] += 1
            res = e.get('result', '')
            if res.startswith('exact core '):
                k = int(res.split()[-1])
                C = {tuple(sorted((tuple(u), tuple(v)))) for u, v in st['cores'][k]}
                Sset = {tuple(sorted(x)) for x in S}
                if C <= Sset:
                    rr['core_subset_of_candidate'] += 1
                else:
                    rr['failures'].append({'it': e['it'], 'what': 'core not subset of candidate'})
        for k, (C, info) in enumerate(zip(st['cores'], st['core_info'])):
            Ce = [(tuple(u), tuple(v)) for u, v in C]
            ok, stats, why = closure(P, Ce)
            tot_core += 1
            if ok:
                rr['cores_refuted'] += 1
                tot_core_ok += 1
            else:
                rr['failures'].append({'core': k, 'what': 'core', 'why': why})
            if info.get('how') == 'combinatorial deletion filter on the candidate':
                rr['how_comb_filter'] += 1
            if info.get('method') != 'combinatorial':
                rr['non_comb_core_methods'] += 1
            if info.get('distinct_rays'):
                rr['distinct_ray_cores'] += 1
        out['runs'][name] = rr
        print(name, json.dumps({k: v for k, v in rr.items() if k != 'failures'}), 'failures:', rr['failures'][:3], flush=True)
    out['totals'] = {'candidates': tot_cand, 'candidates_refuted': tot_cand_ok, 'cores': tot_core,
                     'cores_refuted': tot_core_ok, 'seconds': round(time.time() - t0, 1)}
    print(json.dumps(out['totals']))
    # sanity controls: an edge set that IS realizable must not be refuted
    ctrl = {}
    # (a) empty edge set (trivially realizable: K = I, any orthonormal bases)
    ctrl['empty'] = closure(4, [])[0]
    # (b) maximally entangled K = I with all four settings the standard basis: X_{x,i} = e_i.
    #     Edges (x,i)-(y,j) for i != j are orthogonal: realizable, must not be refuted.
    E = [((x, i), (y, j)) for x in range(4) for y in range(x + 1, 4) for i in range(3) for j in range(3) if i != j]
    ctrl['standard_basis_all_offdiag'] = closure(4, E)[0]
    # (c) K = I, Cabello-type real bases: random real orthonormal bases + all exact orthogonalities among them
    import random
    rnd = random.Random(7)
    fails = 0
    for trial in range(200):
        # bases from the 'standard + sign' family where orthogonalities are exact in integers
        Ms = [[[1, 0, 0], [0, 1, 0], [0, 0, 1]], [[1, 2, 2], [2, 1, -2], [2, -2, 1]],
              [[1, -2, 2], [-2, 1, 2], [2, 2, 1]], [[1, 2, -2], [2, 1, 2], [-2, 2, 1]], [[1, -2, -2], [-2, 1, -2], [-2, -2, 1]]]
        pick = rnd.sample(range(5), 4)
        vec = {(x, i): [Ms[pick[x]][r][i] for r in range(3)] for x in range(4) for i in range(3)}
        allE = [(u, v) for u in vec for v in vec if u < v and u[0] != v[0]
                and sum(a * b for a, b in zip(vec[u], vec[v])) == 0]
        sub = [e for e in allE if rnd.random() < 0.8]
        if closure(4, sub)[0]:
            fails += 1
    ctrl['realizable_K_eq_I_integer_bases_refuted_count_of_200'] = fails
    out['controls'] = ctrl
    print('controls', json.dumps(ctrl))
    with open(os.path.join(HERE, 'closure_results.json'), 'w') as f:
        json.dump(out, f, indent=1)


if __name__ == '__main__':
    main()
