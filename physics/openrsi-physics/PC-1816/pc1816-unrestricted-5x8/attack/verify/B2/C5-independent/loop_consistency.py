#!/usr/bin/env python3
"""Loop-consistency and phase-effect checks (verifier C5-independent).

(1) For every run (main + 4 replicates): the k-th minimized SAT candidate S_k must contain NO
    image (full group S_4 x S_3^4) of any earlier core j < k (those were blocked when S_k was found),
    and core k must be a subset of S_k (checked elsewhere too).  This confirms the cores were found
    one per SAT model of a progressively blocked formula, from scratch (no preloaded cores).
(2) pysat set_phases effect: for each solver used with a phase seed, a formula (a_i v b_i) with
    phases a_i random, b_i true; agreement of the first model with the requested phases.
writes loop_consistency.json
"""
import itertools
import json
import os
import random

from cnf_audit_independent import orbit, TR


def main():
    HERE = os.path.dirname(os.path.abspath(__file__))
    runs = [('main_cadical195', os.path.join(TR, 'state_fresh.json'))]
    for n in ('rep_glucose4_snone', 'rep_cadical195_s1', 'rep_maplechrono_s2', 'rep_minisat22_s3'):
        runs.append((n, os.path.join(TR, 'runs', n, 'state.json')))
    out = {}
    for name, path in runs:
        st = json.load(open(path))
        cores = [frozenset((tuple(u), tuple(v)) if tuple(u) < tuple(v) else (tuple(v), tuple(u)) for u, v in C)
                 for C in st['cores']]
        orbits = [orbit(sorted(C)) for C in cores]
        bad = []
        dup_core = []
        for e in st['log']:
            k = int(e['result'].split()[-1])
            S = frozenset((tuple(u), tuple(v)) if tuple(u) < tuple(v) else (tuple(v), tuple(u)) for u, v in e['candidate'])
            if not cores[k] <= S:
                bad.append(('core not in candidate', k))
            for j in range(k):
                if any(img <= S for img in orbits[j]):
                    bad.append(('candidate contains image of earlier core', k, j))
                    break
            for j in range(k):
                if cores[k] in orbits[j]:
                    dup_core.append((k, j))
        out[name] = {'cores': len(cores), 'violations': bad[:10], 'n_violations': len(bad),
                     'core_is_image_of_earlier_core': dup_core,
                     'orbit_sizes_sum': sum(len(o) for o in orbits),
                     'images_blocked_recorded_sum': sum(i['images_blocked'] for i in st['core_info'])}
        print(name, json.dumps(out[name]), flush=True)
    # (2) phases
    from pysat.solvers import Solver
    ph = {}
    n = 400
    for sname in ('cadical195', 'maplechrono', 'minisat22', 'glucose4'):
        agree = []
        for seed in (1, 2, 3):
            prng = random.Random(seed)
            want = [prng.random() < 0.5 for _ in range(n)]
            s = Solver(name=sname, bootstrap_with=[[i + 1, n + i + 1] for i in range(n)])
            s.set_phases([(i + 1) if want[i] else -(i + 1) for i in range(n)] + [n + i + 1 for i in range(n)])
            assert s.solve()
            m = s.get_model()
            agree.append(sum(1 for i in range(n) if (m[i] > 0) == want[i]) / n)
            s.delete()
        # baseline without phases
        s = Solver(name=sname, bootstrap_with=[[i + 1, n + i + 1] for i in range(n)])
        s.solve()
        m = s.get_model()
        base_true = sum(1 for i in range(n) if m[i] > 0) / n
        s.delete()
        ph[sname] = {'agreement_with_requested_phases': agree, 'fraction_true_without_phases': base_true}
        print(sname, ph[sname], flush=True)
    out['set_phases_effect'] = ph
    with open(os.path.join(HERE, 'loop_consistency.json'), 'w') as f:
        json.dump(out, f, indent=1)


if __name__ == '__main__':
    main()
