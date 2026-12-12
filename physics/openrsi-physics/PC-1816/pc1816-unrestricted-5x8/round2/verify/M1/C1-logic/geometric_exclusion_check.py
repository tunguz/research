#!/usr/bin/env python3
"""Geometric cross-check of the coverage semantics used by coincident_model (B = all groups).

For exact rational configurations (K positive definite, K-orthogonal Alice bases, rich in coincident
rays and cross-setting orthogonalities; generator from semantic_control.py) we build the ACTUAL
steered-basis Bob bases with exact vectors:
  T1(v) = {v, b2 = v x w, b3 = v x b2} with a random rational w (generic completion),
  T2(u,v) = {u, v, u x v} for every cross-setting orthogonal pair,
  T3(q1,q2,q3) = the three vectors, for every cross-setting orthogonal triangle,
and compute which Alice words each basis excludes (every Bob vector orthogonal to some ray of the word).
An exclusion is IN SCOPE when every Bob vector has a killer of the kind the model counts:
  a steered Bob vector q killed by a ray r of the word with r orthogonal to q and r in another setting,
  or (T1 completion vectors) by a ray parallel to v, or (T2 perpendicular) by a ray parallel to u or v.
Model coverage (all groups chosen):  some pair of rays of the word is orthogonal, or some cross triangle
T disjoint from the word has, for every q in T, a ray of the word in another setting orthogonal to q.
Check: every in-scope actual exclusion is model-covered (the model never under-counts in scope).
Also reports actual exclusions that the model does not count (out of scope: same-setting orthogonality,
special incidences) and model-covered words that are not actually excluded (should be none).
usage: geometric_exclusion_check.py P NCONF SEED [OUT.json]
"""
import itertools
import json
import random
import sys

from semantic_control import build_config, cross, dot, iszero, parallel


def main():
    P, nconf, seed = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    rng = random.Random(seed)
    stats = {'configs': 0, 'words': 0, 'model_covered': 0, 'actual_excluded': 0, 'inscope_excluded': 0,
             'inscope_not_model': 0, 'model_not_actual': 0, 'actual_not_model_out_of_scope': 0,
             'configs_with_coincidence': 0, 'max_model_covered': 0}
    bad = []
    kinds = ['I', 'diag', 'gen', 'gen', 'diag']
    k = 0
    while stats['configs'] < nconf:
        cfg = build_config(rng, P, kinds[k % len(kinds)])
        k += 1
        if cfg is None:
            continue
        K, X = cfg
        stats['configs'] += 1
        V = [(x, i) for x in range(P) for i in range(3)]
        vec = lambda w: X[w[0]][w[1]]
        orth = lambda a, b: dot(vec(a), vec(b)) == 0
        coinc = any(parallel(vec(a), vec(b)) for a, b in itertools.combinations(V, 2) if a[0] != b[0])
        stats['configs_with_coincidence'] += coinc
        # bases: list of (kind, defining vertices, list of (bob_vector, role))
        bases = []
        for v in V:
            for _ in range(20):
                w = tuple(rng.randint(-7, 7) for _ in range(3))
                b2 = cross(vec(v), w)
                if iszero(b2):
                    continue
                b3 = cross(vec(v), b2)
                # genericity: completion vectors orthogonal to no ray except those parallel to v
                if all(parallel(vec(r), vec(v)) or (dot(vec(r), b2) != 0 and dot(vec(r), b3) != 0) for r in V):
                    break
            else:
                raise RuntimeError('no generic completion')
            bases.append(('T1', (v,), [(vec(v), ('steered', v)), (b2, ('T1perp', v)), (b3, ('T1perp', v))]))
        for u, v in itertools.combinations(V, 2):
            if u[0] != v[0] and orth(u, v):
                bases.append(('T2', (u, v), [(vec(u), ('steered', u)), (vec(v), ('steered', v)),
                                             (cross(vec(u), vec(v)), ('T2perp', u, v))]))
        for T in itertools.combinations(V, 3):
            if len({t[0] for t in T}) == 3 and all(orth(a, b) for a, b in itertools.combinations(T, 2)):
                bases.append(('T3', T, [(vec(q), ('steered', q)) for q in T]))
        cov_count = 0
        for t in itertools.product(range(3), repeat=P):
            word = [(x, t[x]) for x in range(P)]
            stats['words'] += 1
            model = any(orth(a, b) for a, b in itertools.combinations(word, 2))
            if not model:
                for T in itertools.combinations(V, 3):
                    if len({q[0] for q in T}) == 3 and not (set(T) & set(word)) and \
                            all(orth(a, b) for a, b in itertools.combinations(T, 2)) and \
                            all(any(w[0] != q[0] and orth(q, w) for w in word) for q in T):
                        model = True
                        break
            actual = inscope = False
            for kind, dv, vecs in bases:
                kill_all = True
                kill_in = True
                for bv, role in vecs:
                    killers = [r for r in word if dot(vec(r), bv) == 0]
                    if not killers:
                        kill_all = kill_in = False
                        break
                    if role[0] == 'steered':
                        q = role[1]
                        ok = any(r[0] != q[0] for r in killers)
                    elif role[0] == 'T1perp':
                        ok = any(parallel(vec(r), vec(role[1])) for r in killers)
                    else:
                        ok = any(parallel(vec(r), vec(role[1])) or parallel(vec(r), vec(role[2])) for r in killers)
                    kill_in &= ok
                actual |= kill_all
                inscope |= kill_all and kill_in
                if inscope:
                    break
            stats['model_covered'] += model
            cov_count += model
            stats['actual_excluded'] += actual
            stats['inscope_excluded'] += inscope
            if inscope and not model:
                stats['inscope_not_model'] += 1
                if len(bad) < 5:
                    bad.append({'word': t, 'K': [[str(x) for x in r] for r in K],
                                'X': [[[str(c) for c in v] for v in B] for B in X]})
            if model and not actual:
                stats['model_not_actual'] += 1
            if actual and not model:
                stats['actual_not_model_out_of_scope'] += 1
        stats['max_model_covered'] = max(stats['max_model_covered'], cov_count)
    out = {'P': P, 'seed': seed, 'stats': stats, 'inscope_not_model_examples': bad}
    print(json.dumps(out, default=str))
    print('MODEL COUNTS EVERY IN-SCOPE EXCLUSION' if stats['inscope_not_model'] == 0 else 'MODEL UNDER-COUNTS')
    if len(sys.argv) > 4:
        json.dump(out, open(sys.argv[4], 'w'), indent=1, default=str)


if __name__ == '__main__':
    main()
