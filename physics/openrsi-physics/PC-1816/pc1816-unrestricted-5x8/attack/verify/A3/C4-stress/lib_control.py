#!/usr/bin/env python3
"""C4-stress positive control: no blocking core of the coincident-ray run may be realizable by
Alice bases drawn from ray libraries at a fixed state G inside the admissible region
(s1=1 >= s2 >= s3, s2+s3 > 1, s3 >= 1/26).  Exact cores must not be realizable at ANY positive
definite G (states outside the region are included for them only).

For each (library, G): rays r (normalized), bases = ordinarily orthonormal triples, adjacency
A_G[r, r'] = (|r^* G r'| < 1e-9).  A core embeds if its settings can be assigned bases
(repetition allowed: two settings may use the same basis) and its outcomes a bijection onto the
basis rays so that every core edge lands on an A_G pair.  Own code (DFS with vectorized
pruning); nothing imported from the track.  Writes lib_control.json."""
import itertools, json, os, sys, time
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.normpath(os.path.join(HERE, '../../../..'))
TR = os.path.join(ROOT, 'attack/state/cegar5x8')
NODE_CAP = 2_000_000


def library(name):
    if name == 'e57':
        vals = [0] + [np.exp(2j * np.pi * k / 6) for k in range(6)]
    elif name == 'u12':
        vals = [0] + [np.exp(2j * np.pi * k / 12) for k in range(12)]
    elif name == 'u8':
        vals = [0] + [np.exp(2j * np.pi * k / 8) for k in range(8)]
    elif name == 'gauss':
        vals = [0, 1, -1, 1j, -1j]
    elif name == 'gauss2':
        vals = [0, 1, -1, 1j, -1j, 1 + 1j, 1 - 1j, -1 + 1j, -1 - 1j]
    elif name == 'real2':
        vals = [0, 1, -1, 2, -2]
    elif name == 'real3':
        vals = [0, 1, -1, 2, -2, 3, -3]
    rays = []
    for v in itertools.product(vals, repeat=3):
        v = np.array(v, complex)
        n = np.linalg.norm(v)
        if n < 1e-9:
            continue
        v = v / n
        if any(abs(abs(np.vdot(v, r)) - 1) < 1e-9 for r in rays):
            continue
        rays.append(v)
    return np.array(rays)


def bases(R):
    O = np.abs(R.conj() @ R.T) < 1e-9
    n = len(R)
    out = []
    for i in range(n):
        for j in range(i + 1, n):
            if not O[i, j]:
                continue
            for k in range(j + 1, n):
                if O[i, k] and O[j, k]:
                    out.append((i, j, k))
    return out


def options(B):
    opt = []
    for b in B:
        for p in itertools.permutations(range(3)):
            opt.append([b[p[0]], b[p[1]], b[p[2]]])
    return np.array(opt, int)


def embed(core, A, opt):
    """DFS over settings; returns (found_assignment or None, nodes, capped)."""
    parts = sorted({u[0] for e in core for u in e})
    # order settings: most edges to already-ordered settings first
    order = []
    while len(order) < len(parts):
        best = max((p for p in parts if p not in order),
                   key=lambda p: (sum(1 for u, v in core if (u[0] == p and v[0] in order) or (v[0] == p and u[0] in order)),
                                  sum(1 for u, v in core if p in (u[0], v[0]))))
        order.append(best)
    # edges to earlier settings, per level: list of (i_this, earlier_setting, j_earlier)
    lev = []
    for k, p in enumerate(order):
        L = []
        for u, v in core:
            u, v = tuple(u), tuple(v)
            if u[0] == p and v[0] in order[:k]:
                L.append((u[1], v[0], v[1]))
            elif v[0] == p and u[0] in order[:k]:
                L.append((v[1], u[0], u[1]))
        lev.append(L)
    assign = {}
    nodes = [0]
    capped = [False]

    def rec(k):
        if k == len(order):
            return True
        if nodes[0] > NODE_CAP:
            capped[0] = True
            return False
        mask = np.ones(len(opt), bool)
        for i, q, j in lev[k]:
            r = assign[q][j]
            mask &= A[r, opt[:, i]]
        cand = np.nonzero(mask)[0]
        for c in cand:
            nodes[0] += 1
            assign[order[k]] = opt[c]
            if rec(k + 1):
                return True
            if capped[0]:
                return False
        assign.pop(order[k], None)
        return False

    ok = rec(0)
    return ({int(p): [int(t) for t in assign[p]] for p in assign} if ok else None), nodes[0], capped[0]


def main():
    T0 = time.time()
    pre = json.load(open(os.path.join(TR, 'preload_cores.json')))['cores']
    pre = [c for c in pre if (not c['exact']) or c['exact_coincident']]
    st = json.load(open(os.path.join(TR, 'results/coincident_state.json')))
    cores = [('pre', k, c['edges'], 'exact' if c['exact'] else 'numerical') for k, c in enumerate(pre)]
    cores += [('state', k, C, i['kind']) for k, (C, i) in enumerate(zip(st['cores'], st['core_info']))]
    # states: (label, g, in_region)
    Gs = [('I', [1, 1, 1]), ('1,1,1/4', [1, 1, .25]), ('1,1/2,1/2', [1, .5, .5]), ('1,1/2,1/4', [1, .5, .25]),
          ('1,4/9,1/4', [1, 4 / 9, .25]), ('1,1/2,1/8', [1, .5, .125]), ('1,9/16,1/4', [1, 9 / 16, .25]),
          ('1,1,1/100', [1, 1, .01]), ('1,1/4,1/9', [1, .25, 1 / 9]), ('1,1/4,1/4', [1, .25, .25]),
          ('1,1/2,1/100', [1, .5, .01])]

    def in_region(g):
        s = np.sqrt(np.array(g, float))
        s = s / s.max()
        s = np.sort(s)[::-1]
        return bool(s[0] < s[1] + s[2] - 1e-12 and s[0] <= 26 * s[2])

    libs = ['e57', 'gauss', 'gauss2', 'real2', 'u8', 'u12', 'real3']
    outname = 'lib_control.json'
    if len(sys.argv) > 1:
        libs = sys.argv[1].split(',')
        keep = sys.argv[2].split(';') if len(sys.argv) > 2 else None
        if keep:
            Gs = [t for t in Gs if t[0] in keep]
        outname = f'lib_control_{"_".join(libs)}.json'
    out = {'node_cap': NODE_CAP, 'n_cores': len(cores), 'runs': [], 'violations': []}
    for ln in libs:
        R = library(ln)
        B = bases(R)
        opt = options(B)
        for gl, g in Gs:
            reg = in_region(g)
            G = np.diag(np.array(g, float))
            A = np.abs(R.conj() @ G @ R.T) < 1e-9
            nadj = int(A.sum() // 2)
            t1 = time.time()
            capped = 0
            nodes_tot = 0
            tested = 0
            for src, k, C, kind in cores:
                if (not reg) and kind != 'exact':
                    continue
                tested += 1
                asg, nodes, cap = embed(C, A, opt)
                nodes_tot += nodes
                capped += cap
                if asg is not None:
                    out['violations'].append({'lib': ln, 'G': gl, 'in_region': reg, 'src': src, 'core': k,
                                              'kind': kind, 'assignment': asg})
                    print('VIOLATION', ln, gl, src, k, kind, asg, flush=True)
            rec = {'lib': ln, 'rays': len(R), 'bases': len(B), 'G': gl, 'in_region': reg, 'adjacent_pairs': nadj,
                   'cores_tested': tested, 'capped': capped, 'nodes': nodes_tot, 'time_s': time.time() - t1}
            out['runs'].append(rec)
            print(rec, flush=True)
            out['elapsed_s'] = time.time() - T0
            json.dump(out, open(os.path.join(HERE, outname), 'w'), indent=1)
    print('done', time.time() - T0, 'violations', len(out['violations']))


if __name__ == '__main__':
    main()
