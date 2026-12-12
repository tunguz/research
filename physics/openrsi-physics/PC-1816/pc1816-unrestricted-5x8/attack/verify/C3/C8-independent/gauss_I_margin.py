import sys, numpy as np, json
sys.path.insert(0, '.')
import c8lib as L
F='/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/povm/families/data/cfg_queue1.json'
M = L.Model(L.load_config(F, 'gauss13_18:S5'))
M.set_G(np.eye(3))
vals = [M.sep_value(M.E[w]) for w in range(M.nw)]
# robustness: excludability at slightly perturbed G (I is interior of W?) -- test random G near I
rng = np.random.default_rng(7)
out = {'min_sep_value_at_I_over_words': float(min(vals)), 'n_words': M.nw}
for eps in [1e-3, 1e-2]:
    bad = 0
    for t in range(5):
        H = rng.normal(size=(3,3)) + 1j*rng.normal(size=(3,3)); H = (H + H.conj().T)/2
        G = np.eye(3) + eps * H / np.linalg.norm(H)
        M.set_G(G)
        bad += sum(1 for w in range(M.nw) if not M.feasible(M.E[w]))
    out['unexcludable_word_count_summed_over_5_random_G_at_eps_%g' % eps] = bad
print(out)
json.dump(out, open('out/gauss13_18_I_margin.json', 'w'), indent=1)
