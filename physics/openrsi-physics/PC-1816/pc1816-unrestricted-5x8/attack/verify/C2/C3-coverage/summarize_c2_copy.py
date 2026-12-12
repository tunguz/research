#!/usr/bin/env python3
"""Collect all track-C2 results into results/SUMMARY_C2.json.

Lower bounds are Farley bounds  sum(mu)/max(1, W)  on the fractional cover
over ALL Bob POVMs at G = I (numerical: HiGHS LP, Clarabel SDP).  A
configuration counts as excluded for a target number of Bob settings t when
its bound exceeds t + 1e-6 (ties within 1e-6 are re-run to convergence, see
results/full/), or when it has an Alice word that no Bob POVM excludes."""
import glob
import json
import os
from collections import Counter

HERE = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/povm/survivors'
OUT = os.path.dirname(os.path.abspath(__file__))
R = os.path.join(HERE, 'results')
EPS = 1e-6


def jl(name):
    p = os.path.join(R, name)
    if not os.path.exists(p):
        return []
    out = []
    for line in open(p):
        line = line.strip()
        if line:
            out.append(json.loads(line))
    return out


def full_results():
    out = {}
    for fn in glob.glob(os.path.join(R, 'full', '*.json')):
        d = json.load(open(fn))
        if 'lp_upper' not in d:          # closed-pricing CG records
            d = dict(d, lp_upper=d.get('lp_restricted'))
        key = (d['lib'], tuple(d['idx']))
        if key not in out or d['lb'] > out[key]['lb']:
            out[key] = d
    return out


def merge_lb(files, full):
    """Best lower bound per configuration over several result files."""
    best = {}
    errs = []
    for fn in files:
        for r in jl(fn):
            key = (r['lib'], tuple(r['idx']))
            if r.get('err'):
                errs.append((key, r['err'][:200]))
                continue
            lb = r.get('lb', 0.0)
            if key not in best or lb > best[key]['lb']:
                best[key] = {'lb': lb, 'src': fn, 'status': r.get('status', r.get('method'))}
    for key, d in full.items():
        if key in best and d['lb'] > best[key]['lb']:
            best[key] = {'lb': d['lb'], 'src': 'full/' + d['status'], 'status': d['status'],
                         'exact_value_converged': d['lp_upper'] if d['status'] == 'converged' else None}
    return best, errs


def family_summary(best, errs, threshold, expected=None):
    above = {k: v for k, v in best.items() if v['lb'] > threshold + EPS}
    below = {k: v for k, v in best.items() if v['lb'] <= threshold + EPS}
    lbs = sorted(best.items(), key=lambda kv: kv[1]['lb'])
    return {
        'configurations_with_result': len(best), 'expected': expected,
        'errors': len(errs), 'error_examples': [(list(k), e) for k, e in errs[:3]],
        'threshold': threshold, 'bound_above_threshold': len(above),
        'not_excluded': [(k[0], list(k[1]), v['lb'], v['src']) for k, v in below.items()],
        'smallest_bounds': [(k[0], list(k[1]), round(v['lb'], 4), v['src']) for k, v in lbs[:8]],
        'bound_quantiles': ([round(lbs[int(q * (len(lbs) - 1))][1]['lb'], 3) for q in (0, 0.1, 0.5, 0.9, 1)]
                            if lbs else None),
    }


def main():
    S = {}
    full = full_results()
    S['full_convergence_reruns'] = {'%s %s' % (k[0], list(k[1])): {'value': d['lp_upper'], 'status': d['status']}
                                    for k, d in full.items()}
    # ---------------- E57 six-subsets ----------------
    six = jl('e57_six.jsonl')
    reps = json.load(open(os.path.join(R, 'e57_six_reps.json')))
    S['e57_six_projective'] = {
        'subsets': reps['subsets'], 'group': reps['group'], 'orbit_reps': len(reps['reps']),
        'evaluated': len(six),
        'min_cover_conservative_hist': dict(sorted(Counter(r['min_cons'] for r in six).items())),
        'realizable_min_for_conservative_le_9': [(r['idx'], r['min_real']) for r in six
                                                 if r['min_cons'] is not None and r['min_cons'] <= 9],
        'survivors_after_best_6_conservative_min': min(r['surv6_cons'] for r in six),
    }
    best, errs = merge_lb(['cg_e57_six.jsonl'], full)
    dead = {}
    for r in jl('hard_e57_six.jsonl'):
        if r.get('unexcludable_words', 0) > 0:
            dead[tuple(r['idx'])] = r['unexcludable_words']
    for r in jl('completion_e57_six.jsonl'):
        if not r.get('err') and r['cegar']['single_bad'] > 0:
            dead.setdefault(tuple(r['idx']), r['cegar']['single_bad'])
    for r in jl('fast_e57_hard.jsonl'):
        if not r.get('err'):
            key = ('e57', tuple(r['idx']))
            if key not in best or r['lb'] > best[key]['lb']:
                best[key] = {'lb': r['lb'], 'src': 'fast_e57_hard.jsonl', 'status': r.get('method')}
    all_reps = [tuple(x) for x in reps['reps']]
    excluded_cg = [k for k in all_reps if ('e57', k) in best and best[('e57', k)]['lb'] > 7 + EPS]
    excluded_dead = [k for k in all_reps if k in dead]
    unresolved = [k for k in all_reps if k not in excluded_cg and k not in excluded_dead]
    S['e57_six_povm'] = family_summary({k: v for k, v in best.items()}, errs, 7.0, expected=len(all_reps))
    S['e57_six_povm'].update({
        'orbits_excluded_by_bound_gt_7': len(excluded_cg),
        'orbits_with_unexcludable_words (no game at G=I)': len(excluded_dead),
        'dead_orbits': [[list(k), n] for k, n in dead.items()],
        'unresolved_orbits': [list(k) for k in unresolved],
        'min_bound_among_bounded': min((v['lb'] for v in best.values()), default=None),
    })
    ex = os.path.join(R, 'exact_dead_words.json')
    if os.path.exists(ex):
        E = json.load(open(ex))
        S['exact_dead_word_certificates'] = {
            'configs': len(E), 'certified': sum(1 for e in E if e['certified_word']),
            'list': [(e['idx'], e['certified_word']['word'] if e['certified_word'] else None,
                      e['certified_word']['certificate']['trace'] if e['certified_word'] else None) for e in E]}
    comp = jl('completion_e57_six.jsonl')
    S['e57_six_completion'] = [{
        'idx': r['idx'], 'min_projective_realizable': r['min_real'],
        'partial_covers (covered, survivors, POVM completes, largest single-POVM-excludable subset)':
            [(p['covered'], p['survivors'], p['povm_completes'], p['largest_excludable']) for p in r['partial']],
        'cegar_6proj_plus_1povm': r['cegar']} for r in comp if not r.get('err')]
    # ---------------- extensions ----------------
    for lib, files in (('u12', ['cg_ext6_u12.jsonl', 'fast_ext6_u12.jsonl']),
                       ('real2', ['cg_ext6_real2.jsonl']),
                       ('gauss2', ['fast_ext6_gauss2.jsonl', 'cg_ext6_gauss2.jsonl'])):
        lst = os.path.join(R, 'ext6_%s_list.json' % lib)
        if not os.path.exists(lst):
            continue
        L = json.load(open(lst))
        b, e = merge_lb(files, full)
        b = {k: v for k, v in b.items() if k[0] == lib}
        S['ext6_%s' % lib] = family_summary(b, e, 7.0, expected=len(L['canonical']))
        S['ext6_%s' % lib].update({'parents': len(L['near']), 'extensions': L['n_ext'],
                                   'canonical': len(L['canonical'])})
        proj = jl('ext6_%s.jsonl' % lib)
        S['ext6_%s' % lib]['projective_conservative_min_cover_hist'] = dict(Counter(str(r.get('min_cons')) for r in proj))
    # ---------------- E57 seven-subsets ----------------
    sev = jl('e57_seven.jsonl')
    if sev:
        r7 = json.load(open(os.path.join(R, 'e57_seven_reps.json')))
        b = {('e57', tuple(r['idx'])): {'lb': r['lb'], 'src': 'e57_seven', 'status': r.get('method')}
             for r in sev if not r.get('err')}
        S['e57_seven'] = family_summary(b, [(r['idx'], r['err']) for r in sev if r.get('err')], 6.0,
                                        expected=len(r7['reps']))
    # ---------------- 5x8 ----------------
    b, e = merge_lb(['fast_5x8.jsonl', 'fast_5x8_rev.jsonl', 'cg_5x8.jsonl'], full)
    J = json.load(open(os.path.join(R, 'jobs_5x8_cg.json')))
    S['five_basis_untested'] = family_summary(b, e, 8.0, expected=len(J))
    S['five_basis_untested']['by_lib_done'] = dict(Counter(k[0] for k in b))
    S['five_basis_untested']['by_lib_total'] = dict(Counter(l for l, i in J))
    ed = jl('exact_dead5.jsonl')
    if ed:
        S['five_basis_untested']['exact_dead_certificates'] = {
            'configs': len(ed), 'certified': sum(1 for r in ed if r['certified_word']),
            'by_lib': dict(Counter(r['lib'] for r in ed if r['certified_word']))}
    xc = jl('crosscheck_scs.jsonl')
    if xc:
        S['scs_crosscheck'] = [(r['lib'], r['idx'], r.get('lb'), r.get('lp_upper'), r.get('status')) for r in xc]
    pu = os.path.join(R, 'full_partial_u12_stopped.json')
    if os.path.exists(pu):
        S['u12_full_reruns_stopped_early'] = json.load(open(pu))
    json.dump(S, open(os.path.join(OUT, 'SUMMARY_C2_recomputed.json'), 'w'), indent=1)
    pass


if __name__ == '__main__':
    main()
