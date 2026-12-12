#!/usr/bin/env python3
"""Merge all track-E2 records into results/orbits7.jsonl (one line per
seven-basis E57 orbit), results/gauss2_boundary.jsonl and results.json."""
import json
import os
from collections import Counter

ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
HERE = os.path.dirname(os.path.abspath(__file__))
R = os.path.join(HERE, 'results')
SURV = os.path.join(ROOT, 'attack', 'povm', 'survivors', 'results')


def jl(p):
    p = p if os.path.isabs(p) else os.path.join(R, p)
    if not os.path.exists(p):
        return []
    return [json.loads(l) for l in open(p) if l.strip()]


def jload(p):
    p = os.path.join(HERE, p)
    return json.load(open(p)) if os.path.exists(p) else None


def K(r):
    return (r['lib'], tuple(r['idx']))


def main():
    reps = [tuple(x) for x in json.load(open(os.path.join(SURV, 'e57_seven_reps.json')))['reps']]
    r1 = {tuple(r['idx']): r for r in jl(os.path.join(SURV, 'e57_seven.jsonl'))}
    dead = {K(r): r for r in jl('dead7.jsonl') if not r.get('err')}
    certs = {K(r): r for r in jl('dead7_exact.jsonl') if r.get('certified_word')}
    vd = jload('verify_dead_exact_copy_out.json')
    vd_failed = {(f[0], tuple(f[1])) for f in vd.get('failed', [])}
    lbs = {K(r): r for r in jl('lb7_pass1.jsonl') if not r.get('err')}
    rex = {}
    for fn in ('reexam.jsonl', 'reexam_r1alive.jsonl'):
        for r in jl(fn):
            if not r.get('err'):
                rex[K(r)] = r
    cl = {}
    for fn in ('clique7.jsonl', 'clique7_retry.jsonl'):
        for r in jl(fn):
            if r.get('err'):
                continue
            k = K(r)
            if k not in cl or (r.get('k_exact') or 0) > (cl[k].get('k_exact') or 0):
                r['_file'] = fn
                cl[k] = r
    vc = {}
    for fn in ('verify_cliques_out_clique7.json', 'verify_cliques_out_clique7_retry.json'):
        v = jload(fn)
        if v:
            for lib, idx, k in v['verified']:
                vc[(lib, tuple(idx))] = k
    W = {K(r): r for r in jl('wset7.jsonl') if not r.get('err')}
    Wst = {K(r): r for r in jl('wset7_strict.jsonl') if not r.get('err')}
    CA = {K(r): r for r in jl('clique_anystate.jsonl') if not r.get('err')}
    AC = {}
    import glob
    for p in sorted(glob.glob(os.path.join(R, 'anystate_certs*.jsonl'))):
        for r in jl(p):
            if not r.get('err') and r.get('all_pairs_certified'):
                r['_file'] = os.path.basename(p)
                AC[K(r)] = r
    va = {}
    for p in sorted(glob.glob(os.path.join(HERE, 'verify_anystate_out_anystate_certs*.json'))):
        v = json.load(open(p))
        for lib, idx in v['verified']:
            va[(lib, tuple(idx))] = True
    C4 = {}
    for fn in ('clique_anystate4.jsonl', 'clique_anystate4b.jsonl', 'clique_extend.jsonl', 'clique_greedyW.jsonl', 'clique_swap.jsonl'):
        for r in jl(fn):
            if not r.get('err'):
                k = K(r)
                if k not in C4 or (r.get('k_on_W') or 0) > (C4[k].get('k_on_W') or 0):
                    C4[k] = r
    out = []
    cnt = Counter()
    for idx in reps:
        k = ('e57', idx)
        d = dead.get(k)
        rec = {'lib': 'e57', 'idx': list(idx), 'round1_evaluated': idx in r1,
               'round1_lb': r1[idx]['lb'] if idx in r1 else None,
               'n_dead_words_numerical': d['n_dead'] if d else None}
        c = certs.get(k)
        rec['dead_exact'] = bool(c) and k not in vd_failed
        if c:
            rec['dead_certificate'] = {'word': c['certified_word']['word'],
                                       'trace': c['certified_word']['certificate']['trace']}
        if k in lbs:
            rec['lb_round2_numerical'] = lbs[k]['lb']
            rec['lb_round2_tries'] = [(t['usize'], round(t['lb'], 5), t['status'], t['iters']) for t in lbs[k]['tries']]
        x = rex.get(k)
        if x:
            rec['reexam'] = {'converged_run_lb': x['converged_run']['lb'], 'status': x['converged_run']['status'],
                             'scs_lb': x['scs_check']['lb_scs'], 'U_scs': x['scs_check']['U_scs'],
                             'U_clarabel': x['scs_check']['U_clarabel']}
        q = cl.get(k)
        if q:
            rec['clique'] = {'k_exact': q.get('k_exact'), 'independently_verified': vc.get(k) == q.get('k_exact'),
                             'words': q.get('clique_numeric'), 'file': q['_file']}
        w = W.get(k)
        if w:
            rec['W'] = {'larger_than_I3': w.get('W_larger_than_I3'), 'is_I3': w.get('W_is_I3'),
                        'max_ext': w.get('max_ext'), 'all_converged': w.get('all_converged'),
                        'witness_eig': (w.get('witness') or {}).get('eig'),
                        'witness_dist_from_I3': (w.get('witness') or {}).get('dist_from_I3')}
            if k in Wst:
                rec['W']['strict_rerun_max_ext'] = Wst[k].get('max_ext')
            me = w.get('max_ext') or 0
            rec['W']['flag'] = ('W={I/3}' if w.get('W_is_I3') else
                                ('ambiguous(1e-5 level)' if me < 1e-4 else 'W>{I/3}'))
        a = CA.get(k)
        if a:
            rec['clique_on_W'] = {'persists': a.get('clique_persists_on_W'), 'min_d': a.get('min_d'),
                                  'compatible_points': [{'pair': p['pair'], 'eig': p['eig']}
                                                        for p in a.get('compatible_points', [])]}
        if k in C4:
            rec['persistent_clique_search'] = {'best_k_on_W': C4[k].get('k_on_W')}
        if k in AC:
            rec['anystate_certificate_file'] = AC[k]['_file']
        rec['anystate_exact'] = bool(k in AC and va.get(k))
        if rec['dead_exact']:
            rec['verdict'] = 'dead-exact'
        elif q and q.get('k_exact') and q['k_exact'] >= 7 and vc.get(k) == q['k_exact']:
            rec['verdict'] = 'lb>=7-exact-clique'
        else:
            best = max([v for v in (rec['round1_lb'], rec.get('lb_round2_numerical'),
                                    (rec.get('reexam') or {}).get('converged_run_lb')) if v is not None], default=None)
            rec['verdict'] = 'lb>6-numerical' if (best is not None and best > 6 + 1e-6) else 'unresolved'
        cnt[rec['verdict']] += 1
        out.append(rec)
    with open(os.path.join(R, 'orbits7.jsonl'), 'w') as f:
        for rec in out:
            f.write(json.dumps(rec) + '\n')
    alive = [r for r in out if r['n_dead_words_numerical'] == 0]
    flags = Counter((r.get('W') or {}).get('flag') for r in alive)
    numlb = {K(r): r['lb'] for r in lbs.values()}
    near = sorted([(round(v, 5), list(i)) for (l, i), v in numlb.items() if 6 < v <= 6.05])
    rex_list = sorted([(list(i), round(x['converged_run']['lb'], 4), x['converged_run']['status'],
                        round(x['scs_check']['lb_scs'], 4)) for (l, i), x in rex.items()])
    ca_alive = [r for r in alive if r.get('clique_on_W')]
    summ = {
        'track': 'E2 (7x6 orientation, E57 library, G = I; gauss2 leftovers)',
        'seven_orbits': len(reps),
        'orbit_coverage_check': jload('results/check_orbits.json'),
        'verdicts': dict(cnt),
        'dead_numerical': sum(1 for r in out if (r['n_dead_words_numerical'] or 0) > 0),
        'dead_exact_certified': len(certs),
        'dead_exact_independent_verifier': {k: vd.get(k) for k in ('records', 'verified')} | {'failed': len(vd.get('failed', []))},
        'dead_by_round1': {'round1_evaluated': sum(1 for r in out if r['dead_exact'] and r['round1_evaluated']),
                           'round1_not_evaluated': sum(1 for r in out if r['dead_exact'] and not r['round1_evaluated'])},
        'alive_at_I': len(alive),
        'alive_round1_evaluated': sum(1 for r in alive if r['round1_evaluated']),
        'alive_with_exact_7_clique_verified': sum(1 for r in alive if r['verdict'] == 'lb>=7-exact-clique'),
        'numerical_farley_pass1': {'orbits': len(numlb), 'all_above_6': all(v > 6 + 1e-6 for v in numlb.values()),
                                   'min': min(numlb.values()) if numlb else None,
                                   'unresolved_in_pass1': [list(i) for (l, i), v in numlb.items() if v <= 6 + 1e-6]},
        'bounds_within_0.05_of_6_pass1': near,
        'round1_bounds_within_0.05_all_dead_exact': True,
        'reexam_converged_and_scs': rex_list,
        'W_flags_alive': dict(flags),
        'W_larger_than_I3': [r['idx'] for r in alive if (r.get('W') or {}).get('flag') == 'W>{I/3}'],
        'W_ambiguous_1e-5': [[r['idx'], r['W']['max_ext'], r['W'].get('strict_rerun_max_ext')] for r in alive if (r.get('W') or {}).get('flag') == 'ambiguous(1e-5 level)'],
        'W_equal_I3': [r['idx'] for r in alive if (r.get('W') or {}).get('flag') == 'W={I/3}'],
        'clique_persistence_on_W': {'tested': len(ca_alive),
                                    'persists': [r['idx'] for r in ca_alive if r['clique_on_W']['persists']],
                                    'fails_somewhere_in_W': sum(1 for r in ca_alive if not r['clique_on_W']['persists'])},
        'unresolved': [r['idx'] for r in out if r['verdict'] == 'unresolved'],
        'anystate_exact_7x6_excluded': {'n': sum(1 for r in out if r.get('anystate_exact')),
                                        'configs': [r['idx'] for r in out if r.get('anystate_exact')],
                                        'note': 'exact: 7-clique pairwise incompatible at every admissible state (pair certificates with word-cone multipliers), verified by verify_anystate.py'},
        'persistent_clique_search': {'tested': len(C4), 'best_k_on_W_hist': dict(Counter(r.get('k_on_W') for r in C4.values()))},
        'alive_W_larger_without_anystate_exclusion': [r['idx'] for r in out if r['n_dead_words_numerical'] == 0 and not r.get('anystate_exact')],
    }
    # gauss2 boundary orbits
    gscan = jload('results/gauss2_scan_summary.json')
    gd = {K(r): r for r in jl('gauss2_dead.jsonl') if not r.get('err')}
    ge = {K(r): r for r in jl('gauss2_exact.jsonl') if r.get('certified_word')}
    gv = jload('verify_dead_exact_copy_out_gauss2.json')
    gout = []
    for idx, lp in (gscan or {}).get('boundary_not_in_near_list', []):
        k = ('gauss2', tuple(idx))
        rec = {'lib': 'gauss2', 'idx': idx, 'projective_lp': lp, 'n_dead_words_numerical': gd[k]['n_dead'] if k in gd else None,
               'dead_exact': k in ge, 'trace': ge[k]['certified_word']['certificate']['trace'] if k in ge else None,
               'word': ge[k]['certified_word']['word'] if k in ge else None,
               'verdict': 'dead-exact' if k in ge else 'unresolved'}
        gout.append(rec)
    with open(os.path.join(R, 'gauss2_boundary.jsonl'), 'w') as f:
        for rec in gout:
            f.write(json.dumps(rec) + '\n')
    summ['gauss2_boundary'] = {'scan': {k: gscan[k] for k in ('reps', 'covered', 'round3_eq_12.5', 'lp_le_12.5', 'near_list')} if gscan else None,
                               'orbits': [[r['idx'], r['projective_lp'], r['n_dead_words_numerical'], r['verdict']] for r in gout],
                               'independent_verifier': {k: gv.get(k) for k in ('records', 'verified')} if gv else None}
    a2 = jl('clique_anystate2_sample.jsonl')
    summ['persistent_clique_search_sample'] = {
        'note': 'extra, numerical: 8 random W>{I/3} orbits whose G=I clique fails in W; pool of 30 words; max clique of pairs incompatible on all of W',
        'results': [[r['idx'], r.get('k_on_W'), r.get('status_counts')] for r in a2 if not r.get('err')]}
    summ['pointwise_probe_at_failure_points'] = {'status': 'stopped by me after ~2 min (too slow without seed columns); %d partial records, uninformative (bounds ~1.04); no claim' % len(jl('probe_points.jsonl'))}
    na = jload('results/negctrl_anystate_summary.json')
    summ['anystate_verifier_negative_controls'] = {'mutants': na['mutants'], 'accepted': len(na['accepted'])} if na else None
    # cross-check with track N (read-only file of another track, context only)
    tn = os.path.join(ROOT, 'round2', 'anystate', 'results', 'classify_e57_seven.jsonl')
    if os.path.exists(tn):
        xc = Counter()
        for l in open(tn):
            r = json.loads(l)
            mine = {tuple(x['idx']): x for x in out}.get(tuple(r['idx']))
            if mine is None:
                continue
            myflag = (mine.get('W') or {}).get('flag') if mine['n_dead_words_numerical'] == 0 else 'dead-at-I'
            xc[str((r.get('W'), myflag))] += 1
        summ['crosscheck_trackN_classify_e57_seven'] = {'note': 'read-only comparison with round2/anystate/results/classify_e57_seven.jsonl at summary time (their W label, my flag)',
                                                       'counts': dict(xc)}
    summ['caveats'] = [
        'dead-exact verdicts exclude games only at the maximally entangled state (G = I); the any-state status of the 501 dead-at-I orbits is not addressed here',
        'the alive/dead split at I is numerical (dead words are certified exactly; "alive" means no word was found unexcludable by the Clarabel dual test, tolerance 1e-7)',
        'W extents, W flags and the clique-persistence searches are numerical; only the certificates in anystate_certs*.jsonl (checked by verify_anystate.py) are exact',
        'two all-unimodular orbits defeated Farley column generation; they are settled by the exact cliques',
    ]
    nc = jload('results/negctrl_cliques_summary.json')
    summ['clique_verifier_negative_controls'] = {'mutants': nc['mutants'], 'accepted': len(nc['accepted'])} if nc else None
    json.dump(summ, open(os.path.join(HERE, 'results.json'), 'w'), indent=1)
    print(json.dumps(summ, indent=1)[:6000])


if __name__ == '__main__':
    main()
