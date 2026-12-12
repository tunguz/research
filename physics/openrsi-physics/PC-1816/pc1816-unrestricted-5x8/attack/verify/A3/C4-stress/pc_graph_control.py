#!/usr/bin/env python3
"""C4-stress positive control 2: realize 'core minus one edge' subproblems strictly inside the
admissible region with the independent realizer (indep_real.py), compute the FULL G-adjacency
graph of each realization (|phi_a^* G phi_b| < 1e-7, all pairs of different settings), and
check that no blocking core of the coincident-ray run embeds into it (settings may map to the
same basis; outcomes bijectively).  An embedding would exhibit a realization of that core inside
the region (a false core).  Also self-tests the embedding routine on planted subgraphs.
Writes pc_graph_control.json."""
import json, os, sys, time
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.dont_write_bytecode = True
sys.path.insert(0, HERE)
import indep_real as IR  # noqa
import lib_control as LC  # noqa


def main():
    T0 = time.time()
    minutes = float(sys.argv[1]) if len(sys.argv) > 1 else 8
    pre = json.load(open(os.path.join(LC.TR, 'preload_cores.json')))['cores']
    pre = [c for c in pre if (not c['exact']) or c['exact_coincident']]
    st = json.load(open(os.path.join(LC.TR, 'results/coincident_state.json')))
    cores = [('pre', k, c['edges'], 'exact' if c['exact'] else 'numerical') for k, c in enumerate(pre)]
    cores += [('state', k, C, i['kind']) for k, (C, i) in enumerate(zip(st['cores'], st['core_info']))]
    rng = np.random.default_rng(int(sys.argv[2]) if len(sys.argv) > 2 else 5)
    order = list(range(len(cores)))
    # numerical cores first (their minus-edge subproblems are known to be realizable), then exact
    order.sort(key=lambda t: (cores[t][3] == 'exact', rng.random()))
    out = {'realizations': 0, 'subproblems_tried': 0, 'violations': [], 'selftest': None, 'graph_edges_hist': {}}
    # self-test of the embedding routine: planted random subgraphs of realized graphs must embed
    planted_ok = planted_tot = 0
    for t in order:
        if time.time() - T0 > 60 * minutes:
            break
        src, k, C, kind = cores[t]
        ce, Pc = IR.compress(C)
        drop = int(rng.integers(len(ce)))
        sub = ce[:drop] + ce[drop + 1:]
        sc, Ps = IR.compress(sub)
        out['subproblems_tried'] += 1
        r = IR.solve(sc, Ps, 8, seed=int(rng.integers(1 << 30)), polish=1, polish_nfev=5000)
        if not r['realized']:
            continue
        z = np.array(r['realization']['z'])
        pb = IR.Prob(sc, Ps)
        V, _, _, _ = pb.vectors(z[None, :])      # Gram-Schmidt part does not depend on the margin delta
        V = V[0]
        inf = r['realization']['info']           # the state as computed by the margin used in the solve
        s2, s3 = np.array([inf['s2']]), np.array([inf['s3']])
        g = np.array([1.0, inf['s2'] ** 2, inf['s3'] ** 2])
        # sanity: every subproblem edge must be adjacent at this state
        bad = [e for e in sc if abs(np.vdot(V[3 * e[0][0] + e[0][1]], g * V[3 * e[1][0] + e[1][1]])) > 1e-9]
        if bad:
            out.setdefault('state_mismatch', 0)
            out['state_mismatch'] += 1
            continue
        n = 3 * Ps
        A = np.zeros((n, n), bool)
        for a in range(n):
            for b in range(n):
                if a // 3 != b // 3:
                    A[a, b] = abs(np.vdot(V[a], g * V[b])) < 1e-7
        # within-setting pairs are never G-adjacent unless numerically so; keep exact values
        for a in range(n):
            for b in range(n):
                if a // 3 == b // 3 and a != b:
                    A[a, b] = abs(np.vdot(V[a], g * V[b])) < 1e-7
        ne = int(sum(A[a, b] for a in range(n) for b in range(a + 1, n)))
        out['graph_edges_hist'][str(ne)] = out['graph_edges_hist'].get(str(ne), 0) + 1
        out['realizations'] += 1
        opt = []
        import itertools
        for x in range(Ps):
            for p in itertools.permutations(range(3)):
                opt.append([3 * x + p[0], 3 * x + p[1], 3 * x + p[2]])
        opt = np.array(opt)
        # planted self-test: the realized graph's own cross edges (as a 'core') must embed
        cross = [((a // 3, a % 3), (b // 3, b % 3)) for a in range(n) for b in range(a + 1, n) if A[a, b] and a // 3 != b // 3]
        if cross:
            planted_tot += 1
            asg, _, _ = LC.embed(cross, A, opt)
            planted_ok += asg is not None
        for src2, k2, C2, kind2 in cores:
            asg, nodes, cap = LC.embed(C2, A, opt)
            if asg is not None:
                v = {'core_src': src2, 'core': k2, 'kind': kind2, 'from_subproblem_of': [src, k], 'dropped': drop,
                     'state': [1.0, float(s2[0]), float(s3[0])], 'slack': float(s2[0] + s3[0] - 1), 'z': z.tolist(),
                     'sub_edges': sc}
                out['violations'].append(v)
                print('VIOLATION', src2, k2, kind2, 'from', src, k, v['state'], flush=True)
        out['selftest'] = {'planted_tot': planted_tot, 'planted_ok': planted_ok}
        out['elapsed_s'] = time.time() - T0
        json.dump(out, open(os.path.join(HERE, 'pc_graph_control.json'), 'w'), indent=1, default=float)
    out['elapsed_s'] = time.time() - T0
    json.dump(out, open(os.path.join(HERE, 'pc_graph_control.json'), 'w'), indent=1, default=float)
    print(json.dumps({k: v for k, v in out.items() if k != 'violations'}), 'violations', len(out['violations']))


if __name__ == '__main__':
    main()
