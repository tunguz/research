#!/usr/bin/env python3
"""C8 audit: positive controls for the lazy-blocking path of exact_cegar.py (5x8).

(1) Soundness control: no exactly certified edge set (P4, P5, X4, X5) may embed into the
    G-adjacency graph of a known realizable configuration with a Schmidt-rank-3 state:
      - the 48 exact greedy realizations in nonmax/results/greedy_rich.json (general G);
      - the real analogue of Cabello's configuration (followup/real-analogue-game.json, G = I).
    Uses nonmax/embed.py (the routine exact_cegar.py uses for lazy hits).
(2) embed() control: every certified set, randomly relabelled into 5 settings and padded with
    random extra edges, must be found by embed(); every returned image is validated.
(3) embed() vs brute force on random graphs for a sample of 4-setting sets.
Read-only use of the archived files; writes only pc_control.json next to this script.
"""
import itertools
import json
import os
import random
import sys

import numpy as np

ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
NONMAX = os.path.join(ROOT, 'nonmax')
CERT = os.path.join(ROOT, 'attack', 'exact', 'certify')
sys.path.insert(0, NONMAX)
import embed as EM  # noqa: E402


def canon(e):
    u, v = e
    return (u, v) if u < v else (v, u)


def load_sets():
    out = []
    srcs = [('P4', os.path.join(NONMAX, 'results', 'cegar_P4B11_state.json')),
            ('P5', os.path.join(NONMAX, 'results', 'cegar_B8_state.json')),
            ('X4', os.path.join(CERT, 'exact_cegar_X4_state.json')),
            ('X5', os.path.join(CERT, 'exact_cegar_X5_state.json'))]
    for tag, path in srcs:
        cores = json.load(open(path))['cores']
        for k, C in enumerate(cores):
            f = os.path.join(CERT, 'certificates', f'{tag}_core{k:03d}.json')
            if not os.path.exists(f):
                continue
            cert = json.load(open(f))
            out.append({'label': f'{tag}:{k}', 'edges': [tuple(map(tuple, e)) for e in C],
                        'distinct': bool(cert['assumptions'].get('distinct_rays'))})
    return out


def validate(C, img, graph):
    vm = {}
    for (u, v), (x, y) in zip(C, img):
        for s, t in ((tuple(u), tuple(x)), (tuple(v), tuple(y))):
            if vm.setdefault(s, t) != t:
                return False
    if len(set(vm.values())) != len(vm):
        return False
    pm = {}
    for s, t in vm.items():
        if pm.setdefault(s[0], t[0]) != t[0]:
            return False
    if len(set(pm.values())) != len(pm):
        return False
    gs = {canon((tuple(a), tuple(b))) for a, b in graph}
    return all(canon((tuple(x), tuple(y))) in gs for x, y in img)


def graph_from(phis, G, tol):
    """phis[x][i] = phi_{x,i}; G-adjacency |phi_u^* G phi_v| small (normalised), cross-setting."""
    P = len(phis)
    E, mins = [], []
    rays_coincide = 0
    for x, y in itertools.combinations(range(P), 2):
        for i in range(3):
            for j in range(3):
                a, b = phis[x][i], phis[y][j]
                val = abs(np.conj(a) @ G @ b) / np.sqrt(abs(np.conj(a) @ G @ a) * abs(np.conj(b) @ G @ b))
                if val < tol:
                    E.append(((x, i), (y, j)))
                else:
                    mins.append(val)
                ov = abs(np.conj(a) @ b) / (np.linalg.norm(a) * np.linalg.norm(b))
                if ov > 1 - 1e-9:
                    rays_coincide += 1
    return E, (min(mins) if mins else None), rays_coincide


def main():
    rng = random.Random(20261206)
    sets = load_sets()
    res = {'n_sets': len(sets), 'by_tag': {}}
    for s in sets:
        t = s['label'].split(':')[0]
        res['by_tag'][t] = res['by_tag'].get(t, 0) + 1

    # (1a) greedy realizations
    gr = json.load(open(os.path.join(NONMAX, 'results', 'greedy_rich.json')))
    hits, info = [], []
    for k, conf in enumerate(gr):
        U = np.array(conf['U_re']) + 1j * np.array(conf['U_im'])
        G = np.diag(conf['g'])
        phis = [[U[x][:, i] for i in range(3)] for x in range(len(U))]
        # residual of the stored edges under the README convention phi_u^* G phi_v
        st = [tuple(map(tuple, e)) for e in conf['edges']]
        resid = max(abs(np.conj(phis[u[0]][u[1]]) @ G @ phis[v[0]][v[1]]) for u, v in st)
        # same-setting K-orthonormality check of steered vectors (Lambda conj(phi) are G^-1-orthonormal
        # iff phi are orthonormal); report unitarity defect
        unit = max(np.abs(U[x].conj().T @ U[x] - np.eye(3)).max() for x in range(len(U)))
        E, gap, rc = graph_from(phis, G, 1e-7)
        stored_in = all(canon(e) in {canon(f) for f in E} for e in st)
        info.append({'k': k, 'stored_edges': len(st), 'stored_residual_max': float(resid), 'unitarity_defect': float(unit),
                     'numeric_edges': len(E), 'smallest_nonedge_value': gap, 'stored_subset_of_numeric': stored_in,
                     'coincident_ray_pairs': rc, 'g': conf['g']})
        for s in sets:
            img = EM.embed(s['edges'], E)
            if img is not None:
                hits.append({'config': k, 'set': s['label'], 'distinct': s['distinct'], 'valid': validate(s['edges'], img, E)})
    res['greedy'] = {'n_configs': len(gr), 'embeddings_found': hits, 'configs': info}

    # (1b) real analogue at G = I
    ra = json.load(open(os.path.join(ROOT, 'followup', 'real-analogue-game.json')))
    phis = [[np.array(v['vector'], dtype=float) for v in basis] for basis in ra['alice']]
    E, gap, rc = graph_from(phis, np.eye(3), 1e-12)
    hits2 = []
    for s in sets:
        img = EM.embed(s['edges'], E)
        if img is not None:
            hits2.append({'set': s['label'], 'distinct': s['distinct'], 'valid': validate(s['edges'], img, E)})
    res['real_analogue'] = {'settings': len(phis), 'numeric_edges': len(E), 'smallest_nonedge_value': gap,
                            'coincident_ray_pairs': rc, 'embeddings_found': hits2}

    # (2) relabel + pad: embed must find a valid image
    V5 = [(x, i) for x in range(5) for i in range(3)]
    cross = [(u, v) for u, v in itertools.combinations(V5, 2) if u[0] != v[0]]
    fails, ok = [], 0
    for s in sets:
        C = s['edges']
        parts = sorted({u[0] for e in C for u in e})
        if len(parts) > 5:
            continue
        for rep in range(3):
            f = dict(zip(parts, rng.sample(range(5), len(parts))))
            pm = {p: rng.sample(range(3), 3) for p in parts}
            img = {canon(((f[u[0]], pm[u[0]][u[1]]), (f[v[0]], pm[v[0]][v[1]]))) for u, v in C}
            extra = set(rng.sample(cross, 6))
            graph = sorted(img | {canon(e) for e in extra})
            got = EM.embed(C, graph)
            if got is None or not validate(C, got, graph):
                fails.append({'set': s['label'], 'rep': rep, 'got': got is not None})
            else:
                ok += 1
    res['relabel_pad'] = {'ok': ok, 'fails': fails}

    # (3) embed vs brute force on random graphs (4-setting sets, sample)
    four = [s for s in sets if len({u[0] for e in s['edges'] for u in e}) == 4]
    sample = rng.sample(four, min(8, len(four)))
    agree, disagree, npos = 0, [], 0
    for s in sample:
        C = s['edges']
        parts = sorted({u[0] for e in C for u in e})
        for rep in range(2):
            graph = sorted({canon(e) for e in rng.sample(cross, 40)})
            gs = set(graph)
            bf = False
            for fsel in itertools.permutations(range(5), len(parts)):
                fm = dict(zip(parts, fsel))
                for perms in itertools.product(itertools.permutations(range(3)), repeat=len(parts)):
                    pmm = dict(zip(parts, perms))
                    if all(canon(((fm[u[0]], pmm[u[0]][u[1]]), (fm[v[0]], pmm[v[0]][v[1]]))) in gs for u, v in C):
                        bf = True
                        break
                if bf:
                    break
            got = EM.embed(C, graph)
            eb = got is not None and validate(C, got, graph)
            npos += int(bf)
            if eb == bf and (got is None) == (not bf):
                agree += 1
            else:
                disagree.append({'set': s['label'], 'rep': rep, 'brute': bf, 'embed': got is not None})
    res['brute_force'] = {'agree': agree, 'disagree': disagree,
                          'positives_in_sample': npos}

    # (4) run-consistency: no earlier blocked set (P4/P5/X4 certified, or X5_j with j<k) may embed into
    # X5_k; otherwise the eager blocking or the lazy embed check missed it during the run.
    xs = [s for s in sets if s['label'].startswith('X5:')]
    base = [s for s in sets if not s['label'].startswith('X5:')]
    viol = []
    for k, s in enumerate(xs):
        assert s['label'] == f'X5:{k}'
        for t in base + xs[:k]:
            img = EM.embed(t['edges'], s['edges'])
            if img is not None:
                viol.append({'later': s['label'], 'earlier': t['label'], 'valid': validate(t['edges'], img, s['edges'])})
    res['run_consistency'] = {'checked_pairs': sum(len(base) + k for k in range(len(xs))), 'violations': viol}
    print('run_consistency', res['run_consistency'])
    json.dump(res, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'pc_control.json'), 'w'), indent=1,
              default=str)
    print(json.dumps({'n_sets': res['n_sets'], 'by_tag': res['by_tag'],
                      'greedy_embeddings': len(hits), 'greedy_hits': hits[:10],
                      'greedy_resid_max': max(c['stored_residual_max'] for c in info),
                      'greedy_unit_defect_max': max(c['unitarity_defect'] for c in info),
                      'greedy_stored_subset_all': all(c['stored_subset_of_numeric'] for c in info),
                      'greedy_numeric_edges': [c['numeric_edges'] for c in info],
                      'greedy_min_gap': min(c['smallest_nonedge_value'] for c in info),
                      'greedy_coincident': sum(c['coincident_ray_pairs'] for c in info),
                      'real_analogue': {k: v for k, v in res['real_analogue'].items()},
                      'relabel_pad_ok': ok, 'relabel_pad_fails': len(fails),
                      'brute_agree': agree, 'brute_disagree': disagree, 'brute_positives': npos}, indent=1, default=str))


if __name__ == '__main__':
    main()
