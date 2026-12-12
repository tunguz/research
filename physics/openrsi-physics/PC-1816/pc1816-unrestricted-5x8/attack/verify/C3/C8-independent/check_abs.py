import sys, json, numpy as np
sys.path.insert(0, '.')
import c8lib as L
F='/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/povm/families/data/cfg_queue1.json'
for nm, k in [('eis21_23:S5', 21), ('gauss13_18:S5', 13)]:
    M = L.Model(L.load_config(F, nm))
    print(nm, 'bases', M.m)
    for x, B in enumerate(M.bases):
        A = np.array([[abs(v[i])**2 * k for v in B] for i in range(3)])
        print('  basis', x, np.round(A, 6).tolist())
r = json.load(open('out/eis21_23_W_40.json'))
print('eis W: lambda_min', r['W_G_lambda_min'], 'eigs', r['W_G_eigs_trace1'])
print('sep values of the 8 critical words at I (Tr G=3, ||Z||_F<=1):', np.round(r['sep_values_unexc_I'], 6).tolist())
print('critical-word sep values at W: min', r['min_sep_value_crit_at_W'], 'max', r['max_sep_value_crit_at_W'])
print('critical words (tuples):', r['unexcludable_at_I_words'])
for s in r['subsets']:
    print('seed', s['seed'], 'lp', s['lp'], 'S[:8]', s['S'][:8], 'maxdualsetweight', s['max_dual_set_weight'])
