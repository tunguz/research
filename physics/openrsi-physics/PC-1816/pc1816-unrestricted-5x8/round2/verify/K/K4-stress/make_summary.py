#!/usr/bin/env python3
"""K4-stress: assemble results.json from the individual result files (whatever exists)."""
import json
import os

HERE = os.path.dirname(os.path.abspath(__file__))
R = os.path.join(HERE, 'results')


def load(name):
    try:
        return json.load(open(os.path.join(R, name)))
    except Exception as e:      # missing or partial
        return {'missing_or_unreadable': str(e)}


def main():
    out = dict(claim='K4', verifier='K4-stress', labels='all numerical (floating point); no exact certificates')
    cmp_ = load('compare_repro.json')
    out['reproduction'] = cmp_
    cc = load('crosscheck.json')
    out['crosscheck_measure_code'] = dict(controls=cc.get('controls'), summary=cc.get('summary'))
    ra = load('replayA.json')
    out['replay_partA_all_frames_quad'] = {k: v for k, v in ra.items() if k not in ('records',)}
    adv = {}
    for g in ('smalls2', 'larges3', 'vertex'):
        d = load('adv_%s.json' % g)
        if 'records' in d:
            adv[g] = dict(capped=d.get('capped'), seconds=d.get('seconds'),
                          table=[dict(s=r['s'], rule=r['rule'], bound=r['bound'], runs=r['runs'],
                                      best_ratio_quad=r['best_ratio_quad'], best_measure_quad=r['best_measure_quad'],
                                      best_from=r['best'][0]['desc'],
                                      track_exact_4000_ratio_of_best=(r['best'][0]['track_exact_4000'] / r['bound']
                                                                      if r['bound'] > 0 else r['best'][0]['track_exact_4000']))
                                 for r in d['records']])
            rat = [r['best_ratio_quad'] for r in d['records'] if r['best_ratio_quad'] is not None]
            zero = [r['best_measure_quad'] for r in d['records'] if r['bound'] <= 0]
            adv[g]['max_ratio'] = max(rat) if rat else None
            adv[g]['max_measure_where_bound_is_0'] = max(zero) if zero else None
        else:
            adv[g] = d
    out['adversarial_search'] = adv
    ms = load('multi_stress.json')
    out['multi_input_selection'] = dict(summary=ms.get('summary'), controls=ms.get('controls'),
                                        controls_all_failed_as_required=ms.get('controls_all_failed_as_required'),
                                        n_cases=len(ms.get('records', [])),
                                        n_failed=sum(1 for r in ms.get('records', []) if not r['success']))
    sp_ = load('spread_stress.json')
    out['multi_input_spread_stress'] = {k: v for k, v in sp_.items() if k != 'records'}
    lt = load('local_tight.json')
    out['local_attack_around_tight_frames'] = lt
    out['tightness_side_observation'] = dict(numerical=load('tight_check.json'), symbolic=load('tight_symbolic.json'))
    json.dump(out, open(os.path.join(HERE, 'results.json'), 'w'), indent=1, default=str)
    print(json.dumps(out, default=str)[:6000])


if __name__ == '__main__':
    main()
