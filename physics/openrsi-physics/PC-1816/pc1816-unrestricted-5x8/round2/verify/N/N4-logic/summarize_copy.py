#!/usr/bin/env python3
"""Build results/results.json (summary of track N) from the JSONL/JSON outputs."""
import glob
import json
import os
from collections import Counter, defaultdict

HERE = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/anystate'
R = os.path.join(HERE, 'results')


def jl(p):
    p = os.path.join(R, p)
    if not os.path.exists(p):
        return []
    return [json.loads(l) for l in open(p) if l.strip()]


def main():
    jobs = {(j['lib'], tuple(j['idx'])): j for j in json.load(open(os.path.join(R, 'jobs.json')))}
    cls = jl('classify.jsonl')
    certs = {}
    for r in jl('wcert_log.jsonl'):
        if r.get('ok'):
            certs[(r['lib'], tuple(r['idx']))] = r
    out = {'track': 'N: any-state extension of the round-one library exclusions',
           'labels': {
               'W_empty': 'EXACT: Hermitian dual certificates (Q(omega) for e57; Q(i) for real2, gauss2; u12 rays in Z[zeta12] with H in Q(i)), '
                          'checked by the standalone standard-library checker verify_wempty.py (libraries rebuilt exactly)',
               'W_class_nonempty': 'NUMERICAL: Clarabel SOCP (2x2 PSD blocks as second-order cones); SCS cross-check on a sample',
               'covers_and_robust_bounds': 'NUMERICAL: HiGHS LP + Clarabel SOCP column generation, Farley bounds; robust bounds over an outer approximation W\'\' of W'}}
    by_src = defaultdict(Counter)
    by_lib = defaultdict(Counter)
    for r in cls:
        by_src[r['source']][r['W']] += 1
        by_lib['%s_m%d' % (r['lib'], r['m'])][r['W']] += 1
    out['n_configurations'] = len(cls)
    out['W_class_by_source'] = {k: dict(v) for k, v in sorted(by_src.items())}
    out['W_class_by_library'] = {k: dict(v) for k, v in sorted(by_lib.items())}
    empt = [r for r in cls if r['W'] == 'empty']
    out['n_W_empty_numerical'] = len(empt)
    out['n_W_empty_exact_certified'] = sum(1 for r in empt if (r['lib'], tuple(r['idx'])) in certs)
    out['W_empty_without_certificate'] = [[r['lib'], r['idx']] for r in empt if (r['lib'], tuple(r['idx'])) not in certs]
    out['certificate_stats'] = {'n': len(certs), 'words_per_certificate': dict(Counter(c['nwords'] for c in certs.values())),
                                'denominators': dict(Counter(c['den'] for c in certs.values())),
                                'min_margin_eps': min((c['eps'] for c in certs.values()), default=None)}
    sp = os.path.join(R, 'wcerts_sparse.json')
    if os.path.exists(sp):
        cs = json.load(open(sp))['certificates']
        out['certificate_stats']['sparse_words_per_certificate'] = dict(Counter(len(c['words']) for c in cs))
    # E57 six-basis vs round one
    e6 = [r for r in cls if r['source'] == 'e57_six']
    info = lambda r: jobs[(r['lib'], tuple(r['idx']))]['I_info']
    out['e57_six'] = {'n': len(e6), 'W': dict(Counter(r['W'] for r in e6)),
                      'round_one_bound_gt7': sum(1 for r in e6 if (info(r).get('I_lb') or 0) > 7),
                      'round_one_bound_gt7_but_W_empty': sum(1 for r in e6 if (info(r).get('I_lb') or 0) > 7 and r['W'] == 'empty'),
                      'round_one_dead_list_W_empty': sum(1 for r in e6 if 'I_unexcludable' in info(r) and r['W'] == 'empty')}
    n5 = [r for r in cls if r['source'] == 'near5']
    out['near5_round_one_cg_values_of_W_empty'] = {
        'n': sum(1 for r in n5 if r['W'] == 'empty'),
        'min': min((info(r)['I_cg'] for r in n5 if r['W'] == 'empty'), default=None)}
    # non-empty W
    cov = {(r['lib'], tuple(r['idx'])): r for r in jl('wcover.jsonl') if 'err' not in r}
    robust_files = {}
    for fn in sorted(glob.glob(os.path.join(R, 'robust_*.json')) + glob.glob(os.path.join(R, 'check_*.json'))):
        d = json.load(open(fn))
        if 'robust_lb_all_W' not in d:
            continue
        k = (d['lib'], tuple(d['idx']))
        if k not in robust_files or d['robust_lb_all_W'] > robust_files[k]['robust_lb_all_W']:
            robust_files[k] = d
    robsub = defaultdict(list)
    for fn in glob.glob(os.path.join(R, 'robsub_*.json')):
        d = json.load(open(fn))
        robsub[(d['lib'], tuple(d['idx']))].append(d)
    pointcg = {}
    for fn in glob.glob(os.path.join(R, 'pointcg_*.json')):
        d = json.load(open(fn))
        pointcg[(d['lib'], tuple(d['idx']))] = d
    unres = None
    for nmf in ('unresolved_cg.json', 'unresolved_cg2.json'):
        if os.path.exists(os.path.join(R, nmf)):
            u = json.load(open(os.path.join(R, nmf)))
            if unres is None or u['best_farley_lb'] > unres['best_farley_lb']:
                unres = u
    ne = []
    for r in cls:
        if r['W'] == 'empty':
            continue
        key = (r['lib'], tuple(r['idx']))
        T = 44 // r['m']
        e = {'lib': r['lib'], 'idx': r['idx'], 'm': r['m'], 'T': T, 'source': r['source'], 'W': r['W'],
             'round_one_I': info(r), 'tmax_lambda_min': r['tmax'], 'max_abs_support': r.get('max_abs_support'),
             'supports': r.get('supports'), 'max_purity_sampled': r.get('max_purity_sampled'),
             'min_lambda_min_sampled': r.get('min_lmin_sampled'), 'schmidt_at_lmin_point': r.get('schmidt_lmin')}
        if r.get('cond_ii_status'):
            e['cond_ii_status'] = r['cond_ii_status']
        c = cov.get(key)
        best_robust = 0.0
        if c:
            e['centre_cover'] = {k: c['covers'][0][k] for k in ('lb', 'complete')}
            e['n_points'] = len(c['covers'])
            e['min_point_lb'] = c['min_point_lb']
            e['flag_points_centre_weights'] = c['flag_point']
            e['single_round_robust'] = c.get('robust')
            e['points'] = [{'point': p['point'], 'lb': p['lb'], 'complete': p.get('complete'),
                            'purity': p['schmidt']['purity'], 'dist_I3': p['schmidt']['dist_I3'],
                            'eig': p['schmidt']['eig']} for p in c['covers']]
            best_robust = max(best_robust, (c.get('robust') or {}).get('lb_all_W', 0) or 0)
        rf = robust_files.get(key)
        if rf:
            e['robust_cg'] = {'lb_all_W': rf['robust_lb_all_W'], 'settled': rf['settled'],
                              'iters': (rf.get('robust_cg') or {}).get('iters'), 'ncuts': (rf.get('robust_cg') or {}).get('ncuts'),
                              'time': rf.get('time')}
            best_robust = max(best_robust, rf['robust_lb_all_W'])
        if robsub.get(key):
            e['robust_subset'] = [{'k': d['subset_size'], 'seed': d['seed'], 'lb_all_W': d['robust_subset_lb_all_W'],
                                   'complete': d['complete'], 'ncuts': d['ncuts'], 'time': d['time']} for d in robsub[key]]
            best_robust = max([best_robust] + [d['robust_subset_lb_all_W'] for d in robsub[key]])
        if pointcg.get(key):
            e['point_cg'] = pointcg[key]['points']
        if unres and key == (unres['lib'], tuple(unres['idx'])):
            e['unresolved_cg_at_I'] = {'best_farley_lb': unres['best_farley_lb'], 'complete': unres['complete'],
                                       'iters': len(unres['hist'])}
        e['best_robust_lb_all_W'] = best_robust
        ne.append(e)
    out['nonempty_W'] = ne
    settled_I3, settled_robust, open_ = [], [], []
    unresolved_flags = []
    for e in ne:
        key = [e['lib'], e['idx']]
        if e['W'] == 'I3':
            lb = (e.get('centre_cover') or {}).get('lb')
            if e.get('unresolved_cg_at_I'):
                lb = max(lb or 0, e['unresolved_cg_at_I']['best_farley_lb'])
            if lb is not None and lb > e['T'] + 1e-6:
                settled_I3.append(key + [lb])
            else:
                open_.append(key + ['W = {I/3}; no cover bound > T at I (%s)' % lb])
            continue
        if e['best_robust_lb_all_W'] > e['T'] + 1e-6:
            settled_robust.append(key + [round(e['best_robust_lb_all_W'], 4)])
        else:
            open_.append(key + ['W larger than {I/3}; best robust bound %.4f <= T; min sampled point bound %s'
                                % (e['best_robust_lb_all_W'], e.get('min_point_lb'))])
            if e.get('flag_points_centre_weights'):
                unresolved_flags.append(key + [e['flag_points_centre_weights'], e.get('min_point_lb')])
    out['verdicts'] = {
        'W_I3_cover_at_I_gt_T (no game with <= T Bob settings at any state, numerical)': settled_I3,
        'robust_bound_gt_T_on_all_of_W (no game with <= T Bob settings at any state, numerical)': settled_robust,
        'open': open_,
        'flags_with_converged_cover_le_T': [],
        'inconclusive_point_flags_not_covered_by_a_robust_bound': unresolved_flags}
    out['counts'] = {'W_empty_exact': out['n_W_empty_exact_certified'], 'W_I3': sum(1 for e in ne if e['W'] == 'I3'),
                     'W_larger': sum(1 for e in ne if e['W'] == 'larger'),
                     'W_nonempty_without_I3': sum(1 for e in ne if e['W'] == 'nonempty-without-I'),
                     'settled_I3': len(settled_I3), 'settled_robust': len(settled_robust), 'open': len(open_)}
    xc = jl('crosscheck_scs.jsonl')
    out['scs_crosscheck'] = {'n': len(xc), 'agree': sum(1 for o in xc if o.get('agree')),
                             'by_class': dict(Counter(o['clarabel_W'] for o in xc)),
                             'disagree': [[o['lib'], o['idx'], o['clarabel_W'], o.get('scs_status'), o.get('scs_max_abs_support')]
                                          for o in xc if not o.get('agree')]}
    xg = jl('crosscheck_cg_old.jsonl')
    out['cg_crosscheck_vs_round_one_code'] = xg
    out['standalone_checker_logs'] = {}
    for nmf in ('verify_wempty_final.log', 'verify_wempty_sparse.log', 'verify_wempty_e57_seven.log'):
        pth = os.path.join(HERE, 'logs', nmf)
        if os.path.exists(pth):
            out['standalone_checker_logs'][nmf] = open(pth).read().strip().splitlines()[-1]
    c7 = jl('classify_e57_seven.jsonl')
    sup7 = {(r['lib'], tuple(r['idx'])): r for r in jl('classify_e57_seven_supports.jsonl')}
    c7 = [sup7.get((r['lib'], tuple(r['idx'])), r) for r in c7]
    if c7:
        cert7 = {(r['lib'], tuple(r['idx'])) for r in jl('wcert_log_e57_seven.jsonl') if r.get('ok')}
        out['bonus_e57_seven'] = {'n': len(c7), 'W': dict(Counter(r['W'] for r in c7)),
                                  'W_empty_certified_exact': sum(1 for r in c7 if (r['lib'], tuple(r['idx'])) in cert7),
                                  'nonempty': [[r['idx'], r['W'], r.get('tmax')] for r in c7 if r['W'] != 'empty']}
    out['files'] = {
        'core.py': 'SOCP model of W (2x2 Hermitian PSD blocks as Lorentz cones), Clarabel direct; SCS path for cross-checks',
        'make_jobs.py': 'assembles results/jobs.json (4,942 configurations with the round-one G = I data)',
        'classify.py': 'step 1: W empty / {I/3} / larger (max lambda_min, 16 support functions, Schmidt condition (ii))',
        'wcert_any.py': 'step 2: margin SOCP for dual matrices, rounding to Q(omega)/Q(i), exact verification',
        'verify_wempty.py': 'STANDALONE exact checker (standard library only; libraries rebuilt exactly)',
        'crosscheck_scs.py': 'SCS cross-check of the classification on a sample',
        'fastcg.py': 'column generation (fixed G or robust over an outer approximation of W), Farley bounds, IPM duals',
        'wcover.py': 'step 3: extent, point covers (centre weights), single-round robust bound',
        'robust_cg.py': 'step 3: robust column generation with lazy word cuts (+ symmetrised columns with --sym)',
        'robust_subset.py': 'robust column generation on a random word subset (used for e57 [1,4,11,12,16,17])',
        'point_subset.py': 'subset fractional covers at fixed points of W',
        'robust_queue.py, point_cg.py, probe_flag.py, unresolved_cg.py, sparsify_certs.py': 'drivers / auxiliary runs',
        'results/jobs.json': 'configuration list with round-one G = I information',
        'results/classify.jsonl': 'per-configuration W class, max lambda_min point, supports, extreme points, dual word support',
        'results/wcerts.json': 'exact W-emptiness certificates (4,870)',
        'results/wcert_log.jsonl': 'certificate generation log (margins, denominators)',
        'results/crosscheck_scs.jsonl, results/crosscheck_scs_unresolved.json': 'SCS cross-checks',
        'results/wcover.jsonl': 'point covers and single-round robust bounds for non-empty W',
        'results/robust_*.json, results/check_*.json': 'robust column generation results (lazy cuts; *_sym symmetrised)',
        'results/robsub_*.json, results/ptsub_*.json': 'word-subset robust / point bounds',
        'results/classify_e57_seven.jsonl, results/wcerts_e57_seven.json': 'bonus: E57 seven-basis orbits (W class, exact certificates)',
        'logs/': 'run logs'}
    if os.path.exists(os.path.join(R, 'check_unresolved_dual.json')):
        out['unresolved_orbit_independent_dual_check'] = json.load(open(os.path.join(R, 'check_unresolved_dual.json')))
    if 'bonus_e57_seven' in out:
        cov7 = {tuple(r['idx']): r for r in jl('seven_I3_covers.jsonl')}
        for fn in glob.glob(os.path.join(R, 'symcg_I_*.json')):
            d = json.load(open(fn))
            k = tuple(d['idx'])
            if k not in cov7 or d['best_farley_lb'] > cov7[k]['farley_lb_at_I']:
                cov7[k] = {'idx': d['idx'], 'farley_lb_at_I': d['best_farley_lb'], 'complete': d['complete'], 'method': 'symmetrised CG'}
        out['bonus_e57_seven']['I3_covers_at_I'] = list(cov7.values())
        out['bonus_e57_seven']['I3_settled_T6'] = sum(1 for r in cov7.values() if r['farley_lb_at_I'] > 6 + 1e-6)
    json.dump(out, open('/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/verify/N/N4-logic/results_resummarized.json', 'w'), indent=1)
    short = {k: v for k, v in out.items() if k not in ('nonempty_W', 'bonus_e57_seven')}
    print(json.dumps(short, indent=1)[:12000])
    if 'bonus_e57_seven' in out:
        b = out['bonus_e57_seven']
        print('bonus e57 seven:', b['n'], b['W'], 'certified', b['W_empty_certified_exact'])


if __name__ == '__main__':
    main()
