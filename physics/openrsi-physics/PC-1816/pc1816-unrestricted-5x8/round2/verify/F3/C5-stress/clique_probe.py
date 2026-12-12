#!/usr/bin/env python3
"""At the flagged point (mubF6_s6:000|001|002|004|010|011, D210_t0.10):
 mode 'fn'    : random word pairs; compare the track's Cone.feasible verdict
                with my distance dist_F(G, K(w,s)) -> count false negatives
                (track says infeasible, dist < 1e-8) and false positives.
 mode 'clique': randomized greedy search for pairwise-incompatible sets with
                my pair test, exact-checking every accepted pair; reports the
                largest exactly certified set (>= 10 would support >= 9.8).
Writes flag_probe_<mode>.json."""
import itertools, json, os, sys, time
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import pairdist as PD
from controls import exact_G, pair_dist
TRACK = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/fourier/family'
NAME, POINT = sys.argv[3], sys.argv[4]


def main():
    mode = sys.argv[1]
    secs = float(sys.argv[2])
    specs = PD.load_specs()
    rec = [json.loads(l) for l in open(os.path.join(PD.FAM, sys.argv[5]))]
    rec = [r for r in rec if r['name'] == NAME and r['point'] == POINT][0]
    bases = PD.exact_rays(specs[NAME])
    words = list(itertools.product(*[range(3) for _ in bases]))
    Gf = np.array([[complex(*z) for z in row] for row in rec['G']])
    Gh = (Gf + Gf.conj().T) / 2
    G3 = 3 * Gh / np.trace(Gh).real
    Gq = exact_G(rec['G'])
    rng = np.random.default_rng(11)
    t0 = time.time()
    if mode == 'fn':
        sys.path.insert(0, os.path.join(TRACK, 'lib'))
        import fam_common as FC, run_eval as RE, povm_check as PC
        C = FC.Config(FC.distinct_bases(RE.to_alice(specs[NAME])))
        cone = PC.Cone(C, G3)
        stats = {'pairs': 0, 'mine_compatible': 0, 'mine_incompatible': 0, 'false_negative': 0, 'false_positive': 0}
        examples = []
        while time.time() - t0 < secs:
            i, j = [int(x) for x in rng.choice(len(words), 2, replace=False)]
            o, _, _, _ = pair_dist(bases, words, G3, i, j)
            E = 0
            for g, mk in enumerate(cone.masks):
                if (mk >> i) & 1 and (mk >> j) & 1:
                    E |= 1 << g
            tv = bool(E) and cone.feasible(E)
            stats['pairs'] += 1
            comp = o['dist'] < 1e-8
            stats['mine_compatible' if comp else 'mine_incompatible'] += 1
            if comp and not tv:
                stats['false_negative'] += 1
                if len(examples) < 20:
                    examples.append({'pair': [i, j], 'dist': o['dist']})
            if (not comp) and o['dist'] > 1e-6 and tv:
                stats['false_positive'] += 1
        out = {'mode': mode, 'stats': stats, 'false_negative_examples': examples, 'seconds': round(time.time() - t0, 1)}
    else:
        cache = {}
        best = []
        tries = 0
        while time.time() - t0 < secs:
            tries += 1
            S = []
            for w in rng.permutation(len(words)):
                w = int(w)
                ok = True
                for s in S:
                    key = (min(w, s), max(w, s))
                    if key not in cache:
                        o, _, _, _ = pair_dist(bases, words, G3, key[0], key[1], Gq=Gq, exact=True)
                        cache[key] = bool(o.get('exact_ok')) and o['dist'] > 1e-7
                    if not cache[key]:
                        ok = False
                        break
                if ok:
                    S.append(w)
            if len(S) > len(best):
                best = S
                print('try', tries, 'size', len(S), S, flush=True)
            if time.time() - t0 > secs:
                break
        out = {'mode': mode, 'best_size': len(best), 'best_set': best, 'tries': tries, 'pair_tests': len(cache),
               'seconds': round(time.time() - t0, 1), 'note': 'every pair of best_set exactly certified (pairdist.exact_check)'}
    json.dump(out, open(os.path.join(HERE, 'clique_%s_%s.json' % (NAME.replace(':','_').replace('|','-'), POINT)), 'w'), indent=1)
    print(json.dumps(out)[:2000], flush=True)


if __name__ == '__main__':
    os.environ.setdefault('OMP_NUM_THREADS', '1')
    main()
