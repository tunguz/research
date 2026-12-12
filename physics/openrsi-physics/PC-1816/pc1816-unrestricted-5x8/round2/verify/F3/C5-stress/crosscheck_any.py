#!/usr/bin/env python3
"""Cross-check a word set at the flagged point three ways, pair by pair:
my exact certificate (pairdist), the primal distance by cvxpy (independent
formulation) and the track's own Cone.feasible verdict.
Usage: check_set_crosscheck.py JSONFILE KEY  (set read from JSONFILE[KEY])"""
import itertools, json, os, sys
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import pairdist as PD
from controls import exact_G, pair_dist, primal_residual
TRACK = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/fourier/family'
NAME, POINT, SRC = sys.argv[3], sys.argv[4], sys.argv[5]


def main():
    S = json.load(open(sys.argv[1]))[sys.argv[2]]
    specs = PD.load_specs()
    rec = [json.loads(l) for l in open(os.path.join(PD.FAM, SRC))]
    rec = [r for r in rec if r['name'] == NAME and r['point'] == POINT][0]
    bases = PD.exact_rays(specs[NAME])
    words = list(itertools.product(*[range(3) for _ in bases]))
    Gf = np.array([[complex(*z) for z in row] for row in rec['G']])
    Gh = (Gf + Gf.conj().T) / 2
    G3 = 3 * Gh / np.trace(Gh).real
    Gq = exact_G(rec['G'])
    sys.path.insert(0, os.path.join(TRACK, 'lib'))
    import fam_common as FC, run_eval as RE, povm_check as PC
    C = FC.Config(FC.distinct_bases(RE.to_alice(specs[NAME])))
    cone = PC.Cone(C, G3)
    rows = []
    for i, j in itertools.combinations(S, 2):
        o, lc, pu, z = pair_dist(bases, words, G3, i, j, Gq=Gq, exact=True)
        resid, pst = primal_residual(G3, lc, pu)
        E = 0
        for g, mk in enumerate(cone.masks):
            if (mk >> i) & 1 and (mk >> j) & 1:
                E |= 1 << g
        tv = bool(E) and cone.feasible(E)
        rows.append({'pair': [i, j], 'words': [list(words[i]), list(words[j])], 'dual_dist': o['dist'], 'exact_ok': o['exact_ok'],
                     'primal_residual': resid, 'primal_status': pst, 'track_cone_feasible': bool(tv),
                     'n_lines': len(lc), 'n_planes': len(pu), 'n_track_generators': bin(E).count('1')})
    summ = {'set': S, 'size': len(S), 'pairs': len(rows), 'exact_ok': sum(r['exact_ok'] for r in rows),
            'min_primal_residual': min(r['primal_residual'] for r in rows),
            'track_says_feasible': sum(r['track_cone_feasible'] for r in rows), 'rows': rows}
    out = os.path.join(HERE, 'crosscheck_%s_%s.json' % (NAME.replace(':','_').replace('|','-'), POINT))
    json.dump(summ, open(out, 'w'), indent=1)
    print({k: v for k, v in summ.items() if k != 'rows'})


if __name__ == '__main__':
    os.environ.setdefault('OMP_NUM_THREADS', '1')
    main()
