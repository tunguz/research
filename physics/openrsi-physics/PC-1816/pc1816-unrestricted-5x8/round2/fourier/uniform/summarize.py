#!/usr/bin/env python3
"""Collect the track-F2 results into results.json (machine-readable summary)."""
import glob
import json
import os
import subprocess

HERE = os.path.dirname(os.path.abspath(__file__))


def last_json(path, key=None):
    out = None
    if not os.path.exists(path):
        return None
    for line in open(path):
        line = line.strip()
        if line.startswith('{'):
            try:
                d = json.loads(line)
            except Exception:
                continue
            if key is None or key in d:
                out = d
    return out


def best_lb(path):
    b = None
    if not os.path.exists(path):
        return None
    for line in open(path):
        if line.startswith('{"iter"'):
            d = json.loads(line)
            b = max(b or 0, d.get('best_lb', 0))
    return b


def run_checker(args):
    try:
        r = subprocess.run(['python3', '-B'] + args, cwd=HERE, capture_output=True, text=True, timeout=1800)
        return json.loads(r.stdout.strip().splitlines()[-1])
    except Exception as e:
        return {'error': repr(e)}


def main():
    res = {'track': 'F2 (uniform any-state bound, seven-basis Fourier configuration)',
           'configuration': 'mubF6_s6:000|001|002|003|004|005: standard basis + diag(1,1,zeta^b) F, b = 0..5',
           'geometry': {'rays': 21, 'special_lines': 90, 'planes': 21, 'generators': 111, 'words': 2187,
                        'symmetries': 72}}
    # fixed-state covers
    fixed = {}
    for tag in ['I', 'D04', 'Q3', 'F2', 'F3', 'F4', 'F6']:
        d = last_json(os.path.join(HERE, 'logs', 'fixed_%s.log' % tag), 'tag')
        if d:
            fixed[tag] = {k: d.get(k) for k in ('G_hvec', 'lp', 'complete', 'best_lb', 'int_upper', 'int_sizes')}
    for tag in ['Q1_stopped', 'CEN_stopped', 'F3', 'F4', 'F6', 'FLOW', 'FFAR']:
        fixed[tag] = {'best_farley_lb': best_lb(os.path.join(HERE, 'logs', 'fixed_%s.log' % tag))}
    res['fixed_state_fractional_covers_numerical'] = fixed
    # union (uniform) bounds
    uni = {}
    for f in sorted(glob.glob(os.path.join(HERE, 'logs', 'region_*.log')) + glob.glob(os.path.join(HERE, 'logs', 'piece_*.log'))):
        tag = os.path.basename(f)[:-4]
        d = last_json(f)
        uni[tag] = {'best_farley_lb': best_lb(f), 'final': d}
    res['union_bounds_numerical'] = uni
    # exact certificates
    ex = {}
    for name, script in [('ball_r006', 'verify_ball.py'), ('ball_r008', 'verify_ball.py'),
                         ('ball_r010', 'verify_ball.py'), ('bp_r015', 'verify_bp.py'), ('bp_r020', 'verify_bp.py'),
                         ('bp_r025', 'verify_bp.py'), ('bp_r030', 'verify_bp.py'), ('whole', 'verify_piece.py')]:
        p = os.path.join(HERE, 'cert', name + '.json')
        if os.path.exists(p):
            ex[name] = run_checker([script, 'cert/%s.json' % name])
    ex['exact_cuts_c1'] = run_checker(['verify_cuts.py', 'cert/exact_cuts_c1.json', 'cert/ball_r008.json'])
    res['exact_certificates'] = ex
    far = []
    for f in ['data/sample_far_a.json', 'data/sample_far_b.json', 'data/sample_far_t.json']:
        p = os.path.join(HERE, f)
        if os.path.exists(p):
            far += json.load(open(p))['points']
    if far:
        from collections import Counter
        res['sample_far_beyond_r02'] = {'points': len(far), 'clique_histogram_pool150': sorted(Counter(x['clique'] for x in far).items()),
                                        'dist_range': [min(x['dist_3G_minus_I'] for x in far), max(x['dist_3G_minus_I'] for x in far)]}
    p = os.path.join(HERE, 'data', 'recheck_low.json')
    if os.path.exists(p):
        rl = json.load(open(p))
        res['recheck_low_clique_points_pool300'] = [{'dist': x['dist'], 'old': x['old_clique'], 'new': x['new_clique']} for x in rl]
    p = os.path.join(HERE, 'logs', 'price_mu_bcs02_r0.21.log')
    if os.path.exists(p):
        res['r02_weights_priced_at_r021'] = last_json(p)
    for extra in ['data/sample_cliques.json', 'data/cliquetree_t2_summary.json', 'data/clique_side_d002.json',
                  'data/clique_top_d002.json']:
        p = os.path.join(HERE, extra)
        if os.path.exists(p):
            d = json.load(open(p))
            if extra.endswith('sample_cliques.json'):
                from collections import Counter
                d = {'points': len(d), 'clique_histogram': sorted(Counter(x['clique'] for x in d).items()),
                     'dist_range': [min(x['dist_3G_minus_I'] for x in d), max(x['dist_3G_minus_I'] for x in d)]}
            res[os.path.basename(extra)[:-5]] = d
    json.dump(res, open(os.path.join(HERE, 'results.json'), 'w'), indent=1, default=str)
    print('wrote results.json')


if __name__ == '__main__':
    main()
