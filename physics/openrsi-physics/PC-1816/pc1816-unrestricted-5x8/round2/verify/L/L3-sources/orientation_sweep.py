"""L3 follow-up (numerical): full 243-word SDP margins at extreme points G_v = m I + (1-3m) v v^dag of
R_m = {Tr G = 1, G >= m I}, m = (22 - sqrt259)/18, for structured and random directions v.
Margin t = max{t : G - t I in C({w})}; t >= 0 iff the word is excludable at G (I is in every C({w}), as the
I/3 run shows).  2 worker processes.  Label: numerical."""
import os
for k in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[k] = "1"
import json
import sys
import time
import itertools
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))


def job(args):
    name, vre, vim = args
    sys.path.insert(0, HERE)
    import orientation_check as oc
    v = np.array(vre) + 1j * np.array(vim)
    G = oc.G_of(v)
    f = oc.frob2_all(G)
    margins = [oc.word_margin(G, oc.WORDS[i])[0] for i in range(243)]
    i = int(np.argmin(margins))
    return {'name': name, 'min_margin': float(margins[i]), 'argmin_word': oc.WORDS[i],
            'max_frob2': float(np.max(f)), 'n_frob_fail': int(np.sum(f > 12.5))}


def main():
    sys.path.insert(0, HERE)
    import orientation_check as oc
    from multiprocessing import get_context
    rng = np.random.default_rng(777)
    dirs = []
    for x in range(5):
        for k in range(3):
            dirs.append(('alice_ray_%d_%d' % (x, k), oc.A[x][k]))
    specials = []
    for (x, k), (y, l) in itertools.combinations([(x, k) for x in range(5) for k in range(3)], 2):
        if x != y:
            p = np.cross(oc.A[x][k], oc.A[y][l]).conj()
            if np.linalg.norm(p) > 1e-9:
                specials.append(('special_%d%d_%d%d' % (x, k, y, l), p))
    idx = rng.choice(len(specials), size=min(25, len(specials)), replace=False)
    dirs += [specials[i] for i in idx]
    for i in range(40):
        z = rng.normal(size=3) + 1j * rng.normal(size=3)
        dirs.append(('random_%d' % i, z))
    args = [(n, list(np.real(v)), list(np.imag(v))) for n, v in dirs]
    t0 = time.time()
    rows = []
    with get_context('spawn').Pool(2) as pool:
        for r in pool.imap_unordered(job, args):
            rows.append(r)
            if len(rows) % 10 == 0:
                with open(os.path.join(HERE, 'orientation_sweep.json'), 'w') as fh:
                    json.dump({'done': len(rows), 'of': len(args), 'rows': rows}, fh, indent=1)
                print(len(rows), 'done', time.time() - t0, flush=True)
    worst = min(rows, key=lambda r: r['min_margin'])
    summary = {'n_directions': len(rows), 'all_words_all_directions_excludable': all(r['min_margin'] > 0 for r in rows),
               'global_min_margin': worst['min_margin'], 'global_min_at': worst['name'], 'global_min_word': worst['argmin_word'],
               'n_directions_with_frob_fail': sum(1 for r in rows if r['n_frob_fail'] > 0),
               'elapsed_s': time.time() - t0, 'rows': rows}
    with open(os.path.join(HERE, 'orientation_sweep.json'), 'w') as fh:
        json.dump(summary, fh, indent=1)
    print(json.dumps({k: v for k, v in summary.items() if k != 'rows'}), flush=True)


if __name__ == '__main__':
    main()
