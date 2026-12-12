#!/usr/bin/env python3
"""C5 independent audit (verifier, not track B2 code).

For each of the five exact-only 4x11 runs (main + 4 replicates) this script, using ONLY its own code
(no import of track code; inputs are read as JSON):
  1. audits the run record: result UNSAT, from scratch (log iterations 0..N-1, no resume line in the
     cegar log), no provisional / realizable entries, one exact core per SAT candidate, and every
     candidate's attempt list is exactly the single combinatorial step;
  2. re-derives, with an independent metric-power closure written here from the mathematics, that the
     WHOLE minimized candidate S and the blocked core C (C subset of S) are contradictory
     (K Hermitian PD; same-setting pairs K-orthogonal; edges Hermitian-orthogonal; no distinct-ray
     assumption);
  3. checks every certificate file step by step with an independent rule checker
     (each fact justified by its premises; base facts are same-setting pairs / core edges;
     the contradiction is valid; no distinct-ray assumption used), and that the certificate's edge
     list equals the saved core;
  4. checks with independent model semantics that the minimized candidate with its Bob groups covers
     all 81 Alice words and uses at most 11 groups.

Rules (all sound for K Hermitian positive definite, all vectors nonzero):
  REL(a,b,m): a^* K^m b = 0 (symmetric).  PROP(a,b,k): a = c K^k b, c != 0 (PROP(b,a,-k)).
  transfer  PROP(a,b,k), REL(b,c,q)             -> REL(a,c,q-k)
  chain     PROP(a,b,k), PROP(b,c,l)            -> PROP(a,c,k+l)
  eigen     PROP(a,a,k), k != 0                 -> PROP(a,a,1)     (eigenvectors of K^k = those of K)
  perp      REL(a,b,m), REL(a,c,m+j), REL(d,b,p), REL(d,c,p+j), and b, K^j c independent (shown by any
            REL(b,c,r): b = l K^j c would give b^* K^r c = conj(l) c^* K^(j+r) c != 0)
                                                -> PROP(a,d,p-m)   (unique common perpendicular in C^3)
  contradiction: REL(a,a,m), or PROP(a,b,k) with REL(a,b,m)  (c^* K^n c > 0).
"""
import gzip
import itertools
import json
import os
import re
import sys
from collections import defaultdict

ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/exact/cegar4x11'
RUNS = [('main_cadical195', os.path.join(ROOT, 'state_fresh.json'), os.path.join(ROOT, 'certificates'),
         os.path.join(ROOT, 'logs', 'fresh_run1.log'))]
for d in ['rep_glucose4_snone', 'rep_cadical195_s1', 'rep_maplechrono_s2', 'rep_minisat22_s3']:
    RUNS.append((d, os.path.join(ROOT, 'runs', d, 'state.json'), os.path.join(ROOT, 'runs', d, 'certificates'),
                 os.path.join(ROOT, 'runs', d, 'cegar.log')))
P = 4
L = 4  # power limit (same as the track's closure)


def V_of(P):
    return [(x, i) for x in range(P) for i in range(3)]


def norm_edges(lst):
    out = set()
    for u, v in lst:
        u, v = tuple(u), tuple(v)
        assert u != v and u[0] != v[0], (u, v)
        out.add((min(u, v), max(u, v)))
    return out


# ------------------------------------------------------------------ independent closure
def contradictory(edges, P=4, L=4, stats=None):
    V = V_of(P)
    rel = defaultdict(set)    # (a,b) -> {m}
    prop = defaultdict(set)   # (a,b) -> {k}

    def arel(a, b, m):
        if abs(m) > L or m in rel[(a, b)]:
            return False
        rel[(a, b)].add(m)
        rel[(b, a)].add(m)
        return True

    def aprop(a, b, k):
        if abs(k) > L or (a == b and k == 0) or k in prop[(a, b)]:
            return False
        prop[(a, b)].add(k)
        prop[(b, a)].add(-k)
        return True

    for x in range(P):
        for i, j in itertools.combinations(range(3), 2):
            arel((x, i), (x, j), 1)
    for u, v in edges:
        arel(u, v, 0)

    def contra():
        for a in V:
            if rel[(a, a)]:
                return ('self', a)
        for (a, b), ks in prop.items():
            if ks and rel[(a, b)]:
                return ('pos', a, b)
        return None

    while True:
        c = contra()
        if c:
            return c
        changed = False
        for (a, b), ks in list(prop.items()):
            for k in list(ks):
                for c_ in V:
                    for q in list(rel[(b, c_)]):
                        changed |= arel(a, c_, q - k)
                    for l in list(prop[(b, c_)]):
                        if a == c_ and k + l == 0:
                            continue
                        changed |= aprop(a, c_, k + l)
                if a == b and k != 0:
                    changed |= aprop(a, a, 1)
        for b in V:
            for c_ in V:
                if b == c_ or not rel[(b, c_)]:
                    continue
                groups = defaultdict(list)
                for a in V:
                    for m in rel[(a, b)]:
                        for n in rel[(a, c_)]:
                            groups[n - m].append((a, m))
                for hits in groups.values():
                    for (a, m), (d, p) in itertools.combinations(hits, 2):
                        if a == d and m == p:
                            continue
                        changed |= aprop(a, d, p - m)
        if not changed:
            if stats is not None:
                stats['rel'] = sum(len(v) for v in rel.values()) // 2
                stats['prop'] = sum(len(v) for v in prop.values()) // 2
            return contra()


# ------------------------------------------------------------------ independent certificate checker
def check_cert(cert, core_edges, P=4):
    assert cert['method'] == 'combinatorial', cert['method']
    assert cert['assumptions'].get('distinct_rays') is False, cert['assumptions']
    assert cert['P'] == P
    assert norm_edges(cert['edges']) == core_edges, 'certificate edges != saved core'
    facts = {}
    prev = -1
    for f in cert['facts']:
        assert f['id'] > prev
        prev = f['id']
        a, b = tuple(f['a']), tuple(f['b'])
        prem = f['premises']
        for p in prem:
            assert p in facts, ('premise missing or later', f['id'], p)
        if f['type'] == 'REL':
            val = (frozenset([a, b]), f['m'])
        else:
            val = None
        r = f['rule']

        def R(i):           # REL fact -> (unordered pair, m)
            g = facts[i]
            assert g['type'] == 'REL'
            return frozenset([tuple(g['a']), tuple(g['b'])]), g['m']

        def Pr(i):          # PROP fact -> set of oriented forms (x, y, k) meaning x = c K^k y
            g = facts[i]
            assert g['type'] == 'PROP'
            x, y, k = tuple(g['a']), tuple(g['b']), g['k']
            return {(x, y, k), (y, x, -k)}

        if r == 'setting':
            assert f['type'] == 'REL' and f['m'] == 1 and a[0] == b[0] and a != b and not prem
        elif r == 'edge':
            assert f['type'] == 'REL' and f['m'] == 0 and not prem and (min(a, b), max(a, b)) in core_edges
        elif r == 'transfer':
            assert f['type'] == 'REL' and len(prem) == 2
            pr, (pair, q) = Pr(prem[0]), R(prem[1])
            ok = False
            for (x, y, k) in pr:     # x = c K^k y, y^* K^q z = 0 -> x^* K^(q-k) z = 0
                if y in pair:
                    z = next(iter(pair - {y})) if len(pair) == 2 else y
                    if frozenset([x, z]) == frozenset([a, b]) and f['m'] == q - k:
                        ok = True
            assert ok, ('transfer', f)
        elif r == 'chain':
            assert f['type'] == 'PROP' and len(prem) == 2
            ok = False
            for (x, y, k) in Pr(prem[0]):
                for (y2, z, l) in Pr(prem[1]):
                    if y2 == y and ((x, z, k + l) in {(a, b, f['k']), (b, a, -f['k'])}):
                        ok = True
            assert ok, ('chain', f)
        elif r == 'eigen':
            assert f['type'] == 'PROP' and len(prem) == 1 and a == b and abs(f['k']) == 1
            ok = any(x == y == a and k != 0 for (x, y, k) in Pr(prem[0]))
            assert ok, ('eigen', f)
        elif r == 'perp':
            assert f['type'] == 'PROP' and len(prem) == 4
            bb, cc = tuple(f['pair'][0]), tuple(f['pair'][1])
            assert bb != cc
            j = f['j']
            ind = f['indep']
            assert ind['kind'] == 'rel', ind
            assert ind['fact'] in facts and R(ind['fact'])[0] == frozenset([bb, cc]), ('indep', f)
            (p1, m), (p2, n), (p3, p), (p4, q) = [R(i) for i in prem]
            # need a with p1={a,bb}, p2={a,cc}; d with p3={d,bb}, p4={d,cc}; n-m=j=q-p; conclusion a=cK^(p-m)d
            def other(pair, w):
                if w not in pair:
                    return None
                rest = pair - {w}
                return next(iter(rest)) if rest else w
            A1, A2, D1, D2 = other(p1, bb), other(p2, cc), other(p3, bb), other(p4, cc)
            assert A1 is not None and A1 == A2 and D1 is not None and D1 == D2, ('perp pairs', f)
            assert n - m == j and q - p == j, ('perp offsets', f)
            assert (A1, D1, p - m) in {(a, b, f['k']), (b, a, -f['k'])}, ('perp conclusion', f)
            assert not (A1 == D1 and m == p)
        else:
            raise AssertionError('unknown rule ' + r)
        facts[f['id']] = f
    c = cert['contradiction']
    if c['rule'] == 'positivity':
        pf, rf = facts[c['prop']], facts[c['rel']]
        assert pf['type'] == 'PROP' and rf['type'] == 'REL'
        assert frozenset([tuple(pf['a']), tuple(pf['b'])]) == frozenset([tuple(rf['a']), tuple(rf['b'])])
    elif c['rule'] == 'self_orthogonal':
        rf = facts[c['fact']]
        assert rf['type'] == 'REL' and tuple(rf['a']) == tuple(rf['b'])
    else:
        raise AssertionError('contradiction rule ' + c['rule'])
    return len(cert['facts'])


# ------------------------------------------------------------------ independent coverage semantics
def covers(S, groups, P=4):
    adj = defaultdict(set)
    for u, v in S:
        adj[u].add(v)
        adj[v].add(u)
    for g in groups:
        g = [tuple(u) for u in g]
        for u, v in itertools.combinations(g, 2):
            if v not in adj[u]:
                return False, 'group not a clique'
    for w in itertools.product(range(3), repeat=P):
        t = {(x, w[x]) for x in range(P)}
        nb = lambda q: bool(adj[q] & t)
        hit = False
        for g in groups:
            g = [tuple(u) for u in g]
            if len(g) == 1:
                ex = g[0] in t and nb(g[0])                         # basis {u, u^perp generic}
            elif len(g) == 2:
                u, v = g
                ex = nb(u) and nb(v) and (u in t or v in t)          # basis {u, v, u x v}
            else:
                ex = all(nb(q) for q in g)                           # basis {u, v, w}
            if ex:
                hit = True
                break
        if not hit:
            return False, f'word {w} not excluded'
    return True, ''


def main():
    out = {}
    tot_cand = tot_cores = tot_rep_certs = 0
    problems = []
    for name, sp, cdir, logp in RUNS:
        st = json.load(open(sp))
        rec = {'state': sp, 'result': st['result'], 'solver': st.get('solver'), 'phase_seed': st.get('phase_seed'),
               'cores': len(st['cores']), 'provisional': len(st['provisional']), 'realizable': len(st['realizable']),
               'log_entries': len(st['log'])}
        logtxt = open(logp).read()
        rec['resume_line_in_log'] = bool(re.search(r'resumed', logtxt))
        rec['log_last_lines'] = logtxt.strip().splitlines()[-2:]
        its = [e['it'] for e in st['log']]
        rec['iterations_from_zero'] = its == list(range(len(its)))
        bad_attempts = []
        bad_closure = []
        bad_cert = []
        bad_cover = []
        not_subset = []
        maxgroups = 0
        cand_edges = []
        core_sizes = []
        for k, e in enumerate(st['log']):
            if e['result'] != f'exact core {k}':
                problems.append((name, k, 'result', e['result']))
            att = e['attempts']
            if not (len(att) == 1 and att[0][0] == 'combinatorial filter on candidate'):
                bad_attempts.append(k)
            S = norm_edges(e['candidate'])
            C = norm_edges(st['cores'][k])
            if not C <= S:
                not_subset.append(k)
            if contradictory(S) is None:
                bad_closure.append(('candidate', k))
            if contradictory(C) is None:
                bad_closure.append(('core', k))
            info = st['core_info'][k]
            if info['iteration'] != e['it'] or info['method'] != 'combinatorial' or info['distinct_rays']:
                problems.append((name, k, 'core_info', info))
            cert = json.load(open(os.path.join(cdir, info['cert_file'])))
            try:
                check_cert(cert, C)
                assert cert['source']['core_index'] == k
            except AssertionError as ex:
                bad_cert.append((k, str(ex)[:200]))
            ok, why = covers(S, e['groups'])
            if not ok:
                bad_cover.append((k, why))
            maxgroups = max(maxgroups, len(e['groups']))
            cand_edges.append(len(S))
            core_sizes.append(len(C))
        # certificate files present beyond the cores?
        files = sorted(f for f in os.listdir(cdir) if f.endswith('.json'))
        rec.update({'cert_files': len(files), 'bad_attempts': bad_attempts, 'bad_closure': bad_closure,
                    'bad_cert': bad_cert, 'bad_cover': bad_cover, 'core_not_subset': not_subset,
                    'max_groups': maxgroups, 'candidate_edges_range': [min(cand_edges), max(cand_edges)],
                    'core_edges_range': [min(core_sizes), max(core_sizes)],
                    'core_settings': dict(sorted(
                        __import__('collections').Counter(len({w[0] for ed in norm_edges(c) for w in ed})
                                                          for c in st['cores']).items()))})
        out[name] = rec
        tot_cand += len(st['log'])
        tot_cores += len(st['cores'])
        if name != 'main_cadical195':
            tot_rep_certs += len(st['cores'])
        print(name, json.dumps({k: v for k, v in rec.items() if k not in ('state',)}), flush=True)
    out['totals'] = {'candidates_all_runs': tot_cand, 'cores_all_runs': tot_cores,
                     'replicate_certificates': tot_rep_certs, 'problems': problems}
    print(json.dumps(out['totals']))
    json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'c5_check_runs.json'), 'w'),
              indent=1)


if __name__ == '__main__':
    main()
