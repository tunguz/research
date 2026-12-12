#!/usr/bin/env python3
"""Collect the N5 audit results into results/results.json."""
import json
import os
OUT = os.path.dirname(os.path.abspath(__file__))
R = os.path.join(OUT, 'results')
TR = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/anystate/results'


def load(p):
    try:
        return json.load(open(p))
    except Exception as e:
        return {'missing': str(e)}


def jl(p):
    try:
        return [json.loads(l) for l in open(p)]
    except Exception as e:
        return [{'missing': str(e)}]


s = {'claim_id': 'N5', 'auditor_lens': 'logic / line-by-line', 'labels': 'all results NUMERICAL (floating point LP/SOCP/SDP) unless stated'}
rob = {}
for tag in ('e57_0-10-13-18-21', 'real2_0-22-23-24-25', 'e57_0-10-13-18-21_sym', 'real2_0-22-23-24-25_sym'):
    o = load(os.path.join(R, 'check_%s.json' % tag))
    rob[tag] = {k: o.get(k) for k in ('robust_lb_all_W', 'cover_seed_point', 'cover_seed_point_complete', 'n_symmetries', 'time')}
    rob[tag]['final_iter'] = (o.get('robust_cg') or {}).get('hist_tail', [None])[-1]
    rob[tag]['iters'] = (o.get('robust_cg') or {}).get('iters')
    ev = load(os.path.join(TR, 'robust_%s.json' % tag))
    if 'missing' not in ev:
        rob[tag]['track_evidence_value'] = ev.get('robust_lb_all_W')
        rob[tag]['track_evidence_iters'] = ev['robust_cg']['iters']
s['A_robust_rerun'] = rob
s['A_independent_exactW_from_scratch_SOC'] = {t: {k: v for k, v in load(os.path.join(R, 'reprice_soc_%s.json' % t)).items() if k != 'support'}
                                             for t in ('e57_0-10-13-18-21', 'real2_0-22-23-24-25', 'e57_0-10-13-18-21_sym', 'real2_0-22-23-24-25_sym')}
s['A_independent_exactW_round_one_CVXPY'] = {t: load(os.path.join(R, 'reprice_%s.json' % t)) for t in ('e57_0-10-13-18-21', 'real2_0-22-23-24-25')}
s['A_negative_control'] = load(os.path.join(R, 'control_soc.json'))
s['A_identity'] = load(os.path.join(R, 'identity_check.json'))
sp = load(os.path.join(R, 'support_precision.json'))
s['A_support_precision'] = {k: {kk: vv for kk, vv in v.items() if kk not in ('clarabel_classify', 'clarabel_tight', 'scs')} for k, v in sp.items()} if 'missing' not in sp else sp
scs = jl(os.path.join(R, 'scs_rerun.jsonl'))
summ = {}
for tag in ('track', 'fresh', 'unresolved'):
    X = [r for r in scs if r.get('sample') == tag]
    ne = [r for r in X if r['clarabel_W'] != 'empty']
    summ[tag] = {'n': len(X), 'agree': sum(1 for r in X if r['agree']),
                 'by_class': {c: sum(1 for r in X if r['clarabel_W'] == c) for c in ('empty', 'I3', 'larger')},
                 'empty_scs_status': sorted(set(r['scs_status'] for r in X if r['clarabel_W'] == 'empty')),
                 'max_abs_diff_vs_clarabel': max((r['max_diff_vs_clarabel'] for r in ne), default=None),
                 'agree_at_1e-6_threshold': sum(1 for r in ne if r.get('agree_1e-6'))}
s['B_scs_rerun'] = summ
s['C_cg_rerun'] = jl(os.path.join(R, 'crosscheck_cg_rerun.jsonl'))
s['A_box_slack_1e-4'] = {t: load(os.path.join(R, 'check_slack1e-4_%s.json' % t)).get('robust_lb_all_W') for t in ('e57_0-10-13-18-21', 'real2_0-22-23-24-25')}
s['B_scs_extra_unsampled_nonempty'] = [{k: v for k, v in r.items() if k != 'scs_supports'} for r in jl(os.path.join(R, 'scs_extra.jsonl'))]
s['notes'] = [
 'robust_cg evidence JSONs say complete=false although the last pricing round is exact with U=1.0: the stop test best_lb > T+0.05 precedes the completeness test (reporting artifact).',
 'how-to-check commands with --check write into the track folder (results/check_*.json, logs/); I ran a path-redirected copy (my_robust_cg.py) with the algorithm unchanged.',
 'evidence files robust_e57_0-10-13-18-21.json / robust_real2_0-22-23-24-25.json come from non-sym runs of an earlier robust_cg.py version; the current code reproduces them exactly (same iteration, cut and word counts).',
 'SCS cross-check uses the same SOCP data as Clarabel (core.solve_W): it checks the solver, not the formulation; agree criterion threshold 1e-3; solved_inaccurate accepted.',
 'old-vs-fast CG cross-check shares evaluator.Config, PC.Cone generator masks, seed columns and PC.lp_dual: it checks the cone solver and the pricing, not the generator set.',
 'consistency with exact answers is one-sided (detects over-estimates only); the robust values equal the exact fractional certificates of the kit (72/8 = 9) and the follow-up (42/4 = 10.5).']
json.dump(s, open(os.path.join(R, 'results.json'), 'w'), indent=1)
print(json.dumps(s, indent=1)[:6000])
