#!/usr/bin/env python3
"""(1) Indexing cross-check: my exact E57 construction (verify_c1.build_library)
against the round-one library definition search/library_sweep (read only, used
solely to confirm that base indices in the reps file mean the same bases).
(2) Negative controls for my own verifier: mutated certificates must be
rejected (shows the checks are not vacuous).
(3) Float sanity of every clique pair certificate (not part of the proof)."""
import itertools
import json
import os
import random
import sys
from fractions import Fraction

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import verify_c1 as V  # noqa: E402

ROOT = V.ROOT
TRACK = V.TRACK


def main():
    out = {}
    rays, seen, vecs, bases = V.build_library()
    # ---------------- (1) indexing cross-check
    sys.path.insert(0, os.path.join(ROOT, 'search'))
    import library_sweep as LS
    LS.init('e57')
    R = [np.asarray(r, complex) for r in LS.RAYS]
    mine = [V.to_complex_vec(v) for v in vecs]
    same = len(R) == len(mine) and all(
        abs(abs(np.vdot(R[i] / np.linalg.norm(R[i]), mine[i] / np.linalg.norm(mine[i]))) - 1) < 1e-12
        for i in range(len(R)))
    out['indexing'] = {'rays_equal_as_projective_points_in_order': bool(same),
                       'bases_equal_in_order': [tuple(b) for b in LS.BASES] == [tuple(b) for b in bases]}
    print(out['indexing'], flush=True)

    rng = random.Random(20261207)
    # ---------------- (2a) dead: break PSD on one plane (must reject)
    dead = [json.loads(l) for l in open(os.path.join(TRACK, 'results/dead7_exact.jsonl')) if l.strip()]
    acc_break = 0
    acc_word = 0
    n_word = 0
    for r in dead:
        r2 = json.loads(json.dumps(r))
        cw = r2['certified_word']
        M, den = V.H_int(cw['certificate']['H'])
        rid = V.word_rays(bases, vecs, rays, r2['idx'], cw['word'])[rng.randrange(7)]
        x1, _ = V.perp_basis(vecs[rid])
        # H' = H - t x1 x1^dag, t = (x1^dag H x1 + 1/den)/|x1|^4 * ... make x1^dag H' x1 < 0
        f = V.form(M, x1, x1)[0]
        n2 = V.hdot(x1, x1)[0]
        t = f // (n2 * n2) + 1  # integer, x1^dag H' x1 = f - t n2^2 < 0
        Mp = [[V.sub(M[i][j], V.mul((t, 0), V.mul(x1[i], V.cj(x1[j])))) for j in range(3)] for i in range(3)]
        Hs = [[[str(Fraction(Mp[i][j][0], den)), str(Fraction(Mp[i][j][1], den))] for j in range(3)] for i in range(3)]
        cw['certificate']['H'] = Hs
        tr = V.trace(Mp)
        cw['certificate']['trace'] = str(Fraction(tr[0], den))
        why, _ = V.check_dead(r2, rays, vecs, bases)
        if why is None:
            acc_break += 1
        # (2b) dead: change one outcome of the word (H kept) -- may legitimately pass
        r3 = json.loads(json.dumps(r))
        cw3 = r3['certified_word']
        pos = rng.randrange(7)
        cw3['word'][pos] = (cw3['word'][pos] + rng.choice([1, 2])) % 3
        rid3 = V.word_rays(bases, vecs, rays, r3['idx'], cw3['word'])
        cw3['ray_indices'] = rid3
        cw3['rays'] = [[[str(p), str(q)] for p, q in vecs[i]] for i in rid3]
        why3, _ = V.check_dead(r3, rays, vecs, bases)
        n_word += 1
        if why3 is None:
            acc_word += 1
    out['negctrl_dead'] = {'psd_broken_mutants': len(dead), 'accepted': acc_break,
                           'word_mutants': n_word, 'word_mutants_accepted (not an error if > 0)': acc_word}
    print(out['negctrl_dead'], flush=True)

    # ---------------- (2c) cliques: relabel one word to a mutated word (certs kept)
    recs = []
    for fn in ('clique7.jsonl', 'clique7_retry.jsonl'):
        recs += [json.loads(l) for l in open(os.path.join(TRACK, 'results', fn)) if l.strip()]
    recs = [r for r in recs if len(r['clique_numeric']) >= 7]
    acc_relabel = 0
    acc_swap = 0
    fmin_line, fmin_plane = [], []
    for r in recs:
        cl = [tuple(w) for w in r['clique_numeric']]
        j = rng.randrange(len(cl))
        w = list(cl[j])
        pos = rng.randrange(7)
        w[pos] = (w[pos] + rng.choice([1, 2])) % 3
        w = tuple(w)
        if w in cl:
            continue
        r2 = json.loads(json.dumps(r))
        r2['clique_numeric'] = [list(w) if tuple(x) == cl[j] else x for x in r2['clique_numeric']]
        for pc in r2['pair_certificates']:
            pc['pair'] = [list(w) if tuple(x) == cl[j] else x for x in pc['pair']]
        why, _ = V.check_clique(r2, rays, vecs, bases)
        if why is None:
            acc_relabel += 1
        # (2d) swap H of two different pairs
        r3 = json.loads(json.dumps(r))
        pcs = r3['pair_certificates']
        a, b = rng.sample(range(len(pcs)), 2)
        pcs[a]['certificate'], pcs[b]['certificate'] = pcs[b]['certificate'], pcs[a]['certificate']
        why3, _ = V.check_clique(r3, rays, vecs, bases)
        if why3 is None:
            acc_swap += 1
        # (3) float sanity per pair
        certs = {frozenset((tuple(pc['pair'][0]), tuple(pc['pair'][1]))): pc['certificate'] for pc in r['pair_certificates']}
        for w1, w2 in itertools.combinations(cl, 2):
            c = certs[frozenset((w1, w2))]
            M, den = V.H_int(c['H'])
            Hc = V.to_complex_mat(M, den)
            assert abs(np.trace(Hc).imag) < 1e-12 and np.trace(Hc).real < 0
            r1 = V.word_rays(bases, vecs, rays, r['idx'], w1)
            r2_ = V.word_rays(bases, vecs, rays, r['idx'], w2)
            for x in r1:
                for y in r2_:
                    if x == y:
                        fmin_plane.append(V.float_check_plane(Hc, V.to_complex_vec(vecs[x])))
                    else:
                        v = np.cross(V.to_complex_vec(vecs[x]), V.to_complex_vec(vecs[y])).conj()
                        v = v / np.linalg.norm(v)
                        fmin_line.append(float(np.real(v.conj() @ Hc @ v)))
    out['negctrl_clique'] = {'records': len(recs), 'relabel_mutants_accepted (not an error if > 0)': acc_relabel,
                             'swap_mutants_accepted (not an error if > 0)': acc_swap}
    out['float_sanity_clique'] = {'min_normalised_line_value': min(fmin_line),
                                  'min_plane_eig': min(fmin_plane) if fmin_plane else None,
                                  'n_line_checks': len(fmin_line), 'n_plane_checks': len(fmin_plane)}
    print(out['negctrl_clique'], out['float_sanity_clique'], flush=True)
    json.dump(out, open(os.path.join(HERE, 'crosscheck_and_negctrl_out.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
