#!/usr/bin/env python3
"""C5 check A: re-create the 7 mutated closure clauses reported in negative_controls.json with own code,
splice each into the full P4B11_M1 CNF (replacing its original clause, located by own search), and run the
checker under test (check_closure_cnf.py --no-distinct) as a subprocess.  Also a positive control.
Writes a_closure_controls.json."""
import json
import os
import shutil
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import c5util as U

SRC = os.path.join(U.PROOF, 'P4B11_M1')
CHECK = os.path.join(U.TRACK, 'check_closure_cnf.py')

V = lambda x, i: (x, i)
MUT = {
    'mutate_trans': ('closure:trans', [(-1, ('P', V(0, 2), V(1, 2), 1)), (-1, ('R', V(0, 2), V(1, 1), 3)),
                                       (1, ('R', V(1, 1), V(1, 2), 3))]),
    'mutate_pole': ('closure:pole', [(-1, ('R', V(0, 0), V(2, 1), 3)), (-1, ('R', V(0, 1), V(2, 1), 2)),
                                     (1, ('P', V(0, 2), V(2, 1), 1))]),
    'mutate_perp': ('closure:perp', [(-1, ('H', V(2, 1), 0, V(0, 2), V(3, 2), 2)),
                                     (-1, ('H', V(2, 2), -2, V(0, 2), V(3, 2), 2)),
                                     (-1, ('I', V(0, 2), V(3, 2))), (1, ('P', V(2, 1), V(2, 2), -1))]),
    'mutate_chain': ('closure:chain', [(-1, ('P', V(0, 2), V(1, 2), 1)), (-1, ('P', V(0, 1), V(0, 2), -3)),
                                       (1, ('P', V(0, 1), V(1, 2), -3))]),
    'perp_without_independence': ('closure:perp', [(-1, ('H', V(0, 1), 0, V(0, 0), V(1, 0), -2)),
                                                   (-1, ('H', V(0, 1), 1, V(0, 0), V(1, 0), -2)),
                                                   (1, ('E', V(0, 1)))]),
    'mutate_eigR_wrong_eigenvector': ('closure:eigR', [(-1, ('E', V(0, 2))), (-1, ('R', V(0, 0), V(0, 1), -3)),
                                                       (1, ('R', V(0, 0), V(0, 1), -2))]),
    'eigR_without_E': ('closure:eigR', [(-1, ('R', V(0, 0), V(0, 1), -3)), (1, ('R', V(0, 0), V(0, 1), -2))]),
}


def run_check(name):
    t0 = time.time()
    r = subprocess.run([U.PY, CHECK, name, '--no-distinct'], capture_output=True, text=True)
    lines = r.stdout.strip().splitlines() or ['']
    return {'returncode': r.returncode, 'last_line': lines[-1][:300], 'seconds': round(time.time() - t0, 1)}


def main():
    cl, secs, vm, inv = U.load(SRC)
    rng = U.sec_ranges(secs)
    nv = U.header_nv(SRC + '.cnf.gz')
    jobs = {}
    info = {}
    for key, (sec, facts) in MUT.items():
        lits = []
        for s, f in facts:
            o = U.fact_to_obj(f)
            vid = inv[o]
            lits.append(s * vid)
        S = set(lits)
        a, b = rng[sec]
        cand = []
        for idx in range(a, b):
            T = set(cl[idx])
            if len(T) == len(S) and len(T ^ S) == 2:
                cand.append(idx)
            elif len(T) == len(S) + 1 and S < T:
                cand.append(idx)
        dec = lambda c: [(1 if l > 0 else -1, vm[abs(l)]) for l in c]
        info[key] = {'section': sec, 'mutated_clause': dec(lits),
                     'original_candidates': [dec(cl[i]) for i in cand[:4]], 'n_candidates': len(cand),
                     'mutated_clause_already_in_cnf': any(set(cl[i]) == S for i in range(len(cl)))}
        idx = cand[0] if cand else a
        new = [list(c) for c in cl]
        new[idx] = lits
        name = os.path.join(U.TMP, 'A_' + key)
        U.write_cnf(name + '.cnf.gz', new, nv)
        json.dump(secs, open(name + '.sections.json', 'w'))
        shutil.copy(SRC + '.varmap.json.gz', name + '.varmap.json.gz')
        jobs[key] = name
    # positive control: unmodified CNF
    jobs['positive_control_unmodified'] = SRC
    res = {}
    with ThreadPoolExecutor(max_workers=2) as ex:
        futs = {k: ex.submit(run_check, n) for k, n in jobs.items()}
        for k, f in futs.items():
            res[k] = f.result()
            print(k, res[k], flush=True)
    out = {'source': SRC, 'controls': {k: dict(info.get(k, {}), checker=res[k]) for k in jobs}}
    out['all_7_rejected'] = all(res[k]['returncode'] != 0 for k in MUT)
    out['positive_accepted'] = res['positive_control_unmodified']['returncode'] == 0
    json.dump(out, open(os.path.join(U.OUT, 'a_closure_controls.json'), 'w'), indent=1, default=str)
    for k in MUT:
        os.remove(jobs[k] + '.cnf.gz')
    print('done', out['all_7_rejected'], out['positive_accepted'])


if __name__ == '__main__':
    main()
