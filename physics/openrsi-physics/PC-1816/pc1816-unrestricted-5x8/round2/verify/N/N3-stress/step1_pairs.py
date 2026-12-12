import os, sys, json, time
for v in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','VECLIB_MAXIMUM_THREADS'): os.environ[v]='1'
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
ROOT='/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
import numpy as np
import n3lib as L

if __name__ == '__main__':
    t0 = time.time()
    af, ae = L.config_exact()
    gen = L.Gen(ae)
    out = {'n_lines': gen.nl, 'n_planes': len(gen.planes), 'n_distinct_rays': len(gen.distinct)}
    # compare with round-one float generators
    sys.path.insert(0, os.path.join(ROOT,'search'))
    import povm_check as PC
    C = PC.Config(af)
    cone = PC.Cone(C, None)
    out['float_n_lines'] = cone.nl
    out['float_masks_equal_as_sets'] = sorted(cone.masks) == sorted(gen.masks)
    d = json.load(open(os.path.join(ROOT,'round2/anystate/results/unresolved_cg2.json')))
    out['words_order_match'] = [list(w) for w in gen.words] == d['words']
    mu = np.array(d['final_mu'])
    D = L.Dist(gen)
    # singletons: every word at I
    sing = []
    for w in range(gen.nw):
        dv, st, _ = D.d(gen.elig(w))
        sing.append(dv)
    sing = np.array(sing)
    out['singleton_max_dist'] = float(sing.max()); out['singleton_argmax'] = int(sing.argmax())
    out['singleton_hist'] = {k: int((sing > 10.0**-k).sum()) for k in range(3, 11)}
    # pairs among the support of mu
    supp = [int(i) for i in np.argsort(-mu) if mu[i] > 1e-9]
    pairs = []
    t1 = time.time()
    for i in range(len(supp)):
        for j in range(i+1, len(supp)):
            a, b = supp[i], supp[j]
            E = gen.elig(a) & gen.elig(b)
            if E == 0:
                pairs.append((a, b, float(mu[a]+mu[b]), None, 'noE')); continue
            dv, st, _ = D.d(E)
            pairs.append((a, b, float(mu[a]+mu[b]), dv, st))
    out['pair_time'] = round(time.time()-t1, 1)
    heavy = [p for p in pairs if p[2] > 1 + 1e-7]
    out['n_pairs'] = len(pairs); out['n_heavy_pairs'] = len(heavy)
    hd = sorted([p for p in heavy if p[3] is not None], key=lambda p: p[3])
    out['heavy_pairs_min_dist'] = hd[:15]
    out['heavy_pairs_dist_hist'] = {k: sum(1 for p in hd if p[3] < 10.0**-k) for k in range(2, 11)}
    out['status_count'] = D.status_count
    out['time'] = round(time.time()-t0, 1)
    json.dump(out, open(os.path.join(HERE, 'step1_pairs.json'), 'w'), indent=1)
    print(json.dumps(out, indent=1))
