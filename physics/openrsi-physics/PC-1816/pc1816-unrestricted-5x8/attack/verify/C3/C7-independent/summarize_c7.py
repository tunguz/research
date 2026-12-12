"""Collect the C7 independent-verification results into results_c7.json."""
import json, glob, os
out = {}
ec = json.load(open('exact_cover.json'))
out['explicit_cover_exact'] = {
    'special_lines': ec['n_special_lines'], 'S_size_hist': ec['S_size_hist'],
    'povmA': ec['povmA'], 'nontrivial_special_line_bases': ec['basis_size_hist'],
    'cover': {k: ec['cover'][k] for k in ('n_bob_settings', 'covers_all', 'sizes')},
    'bases_only_cover_exists': ec['min_cover_bases_only'] is not None}
cg = json.load(open('cg_indep.json'))
out['fractional_cover_numerical_cg'] = {'final_lp': cg['final_lp'], 'ncols': cg['ncols'],
                                        'last_pricing': cg['history'][-1], 'group_order': cg['group_order']}
cc = json.load(open('cert_check.json'))
out['certificate_sdp_distance_check'] = {k: cc[k] for k in ('n_heavy_all', 'n_heavy_sets', 'min_distance_I_to_cone',
                                                            'n_sets_with_distance_below_1e-6', 'n_solver_failures')}
out['certificate'] = {'support_words': cc['support_words'], 'weights_units_1_56': cc['weights_units_1_56'],
                      'total_units': sum(cc['weights_units_1_56']), 'max_units_per_POVM_claimed': 56}
ex = json.load(open('exact_cert.json')); fx = json.load(open('exact_cert_fix.json'))
out['certificate_exact_rational_separators'] = {'n_minimal_heavy_sets': ex['n_minimal'],
    'certified_first_pass_box10': ex['n_exact_certified'], 'recertified_box1000': [r[1] for r in fx['rerun_box_1000_den_1e7']],
    'all_certified': fx['all_minimal_sets_certified_exactly']}
w = {}
for f in ('w_check_one.json', 'w_check_all.json'):
    if os.path.exists(f):
        for k, v in json.load(open(f)).items():
            w[k] = {'eig': v['eig'], 'all_words_excludable': v['all_excludable'], 'max_resid': v['max_resid'],
                    'first_unexcludable': v['first_unexcludable']}
out['W_membership_numerical'] = w
orb = {}
for f in sorted(glob.glob('orbits_m7_*.json')):
    for k, v in json.load(open(f)).items():
        r = {'bases_(a,b)': v['bases'], 'unexcludable_example': v['unexcludable_example']}
        if 'cg' in v:
            r['cg'] = {kk: vv for kk, vv in v['cg'].items() if kk != 'hist'}
        orb[k] = r
out['other_orbits'] = orb
json.dump(out, open('results_c7.json', 'w'), indent=1, default=str)
print(json.dumps(out, indent=1, default=str)[:6000])

# best bounds per orbit parsed from all logs (killed long runs write no JSON)
import re
best = {}
for f in sorted(glob.glob('orbits_m7_*.log')):
    cur = None
    for line in open(f):
        m = re.match(r'orbit (\d+) \[', line)
        if m:
            cur = int(m.group(1))
            if 'unexcludable [(' in line or "unexcludable [[" in line:
                best.setdefault(cur, {})['unexcludable_at_I'] = line.split('unexcludable ')[1].strip()
            continue
        m = re.search(r'master ([\d.]+) .*Farley LB ([\d.]+)', line)
        if m and cur is not None:
            b = best.setdefault(cur, {})
            b['best_farley_lb'] = max(b.get('best_farley_lb', 0.0), float(m.group(2)))
            b['last_master_lp_upper'] = float(m.group(1))
        m = re.search(r"orbit (\d+) CG: \{'converged': True, 'lp': ([\d.]+)", line)
        if m:
            best.setdefault(int(m.group(1)), {})['converged_lp'] = float(m.group(2))
out['other_orbits_best_bounds_from_logs'] = {k: best[k] for k in sorted(best)}
json.dump(out, open('results_c7.json', 'w'), indent=1, default=str)
print(json.dumps(out['other_orbits_best_bounds_from_logs'], indent=0))
