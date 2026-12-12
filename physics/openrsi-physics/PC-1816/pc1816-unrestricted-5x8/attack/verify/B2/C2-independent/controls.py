#!/usr/bin/env python3
"""C2 controls for the independent checker rupfwd (and, for comparison, the track's drup_check).

Sound controls (expected verdict fixed by semantics, not by any checker):
  * a SATISFIABLE formula (confirmed by a solver model that is re-checked clause by clause here) must be
    rejected with ANY proof;
  * a lemma whose RUP check fails under an independent naive Python unit propagation must be rejected.
Weaker controls (expected verdict 'rejected' is the checker contract for incomplete proofs):
  * proof truncated before the top-level conflict; proof with a block of lemmas removed.
Positive controls: the main proof, the track's 20-core minimal proof, and a fresh proof produced here by a
different solver (glucose4 via pysat) for the main CNF.

usage: controls.py OUT_JSON      (runs sequentially: at most one solver/checker process at a time)
"""
import gzip
import json
import os
import random
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
TRACK = os.path.abspath(os.path.join(HERE, '../../../exact/cegar4x11'))
SCR = '/private/tmp/claude-501/s/047177606681/scratchpad/c2v'
RUPFWD = os.path.join(HERE, 'rupfwd')
DRUP = os.path.join(SCR, 'drup_check_track')  # compiled from the track's drup_check.c (comparison only)


def read_cnf_text(path):
    op = gzip.open if path.endswith('.gz') else open
    clauses, cur, nv = [], [], 0
    with op(path, 'rt') as f:
        for line in f:
            s = line.strip()
            if not s or s[0] == 'c':
                continue
            if s[0] == 'p':
                nv = int(s.split()[2])
                continue
            for t in s.split():
                v = int(t)
                if v == 0:
                    clauses.append(cur)
                    cur = []
                else:
                    cur.append(v)
    return nv, clauses


def write_cnf(path, nv, clauses):
    with open(path, 'w') as f:
        f.write(f'p cnf {nv} {len(clauses)}\n')
        for c in clauses:
            f.write(' '.join(map(str, c)) + ' 0\n')


def run_checker(binary, cnf, proof):
    t0 = time.time()
    r = subprocess.run([binary, cnf, proof], capture_output=True, text=True)
    out = r.stdout.strip().splitlines()
    verdict = any(l.strip() == 's VERIFIED' for l in out)
    return {'verified': verdict, 'rc': r.returncode, 'tail': out[-3:], 'seconds': round(time.time() - t0, 1)}


def naive_up_conflict(clauses, assumptions):
    """Independent naive unit propagation (repeated full scans). Returns True iff conflict."""
    val = {}
    for l in assumptions:
        if val.get(-l):
            return True
        val[l] = True
    changed = True
    while changed:
        changed = False
        for c in clauses:
            unassigned = None
            nun = 0
            sat = False
            for l in c:
                if val.get(l):
                    sat = True
                    break
                if not val.get(-l):
                    nun += 1
                    unassigned = l
                    if nun > 1:
                        break
            if sat:
                continue
            if nun == 0:
                return True
            if nun == 1:
                val[unassigned] = True
                changed = True
    return False


def model_satisfies(clauses, model):
    ms = set(model)
    return all(any(l in ms for l in c) for c in clauses)


def main():
    out_path = sys.argv[1]
    from pysat.solvers import Solver
    res = {}
    main_cnf = os.path.join(SCR, 'main.cnf')
    main_drat = os.path.join(SCR, 'main.drat')
    nv, cls = read_cnf_text(main_cnf)
    reg = json.load(open(os.path.join(HERE, 'logs/regen_compare.json')))
    nbase, nlex = reg['expected_counts']['base'], reg['expected_counts']['lex']
    per_core = reg['per_core_orbit_sizes']
    assert nbase + nlex + sum(per_core) == len(cls), 'image block sizes must add up (no cross-core duplicates)'
    proof_lines = open(main_drat).read().splitlines()

    def checkers(tag, cnf, proof, expect):
        r = {'expect_verified': expect, 'rupfwd': run_checker(RUPFWD, cnf, proof)}
        if os.path.exists(DRUP):
            r['track_drup_check'] = run_checker(DRUP, cnf, proof)
        r['rupfwd_as_expected'] = (r['rupfwd']['verified'] == expect) if expect is not None else None
        if 'track_drup_check' in r and expect is not None:
            r['drup_as_expected'] = r['track_drup_check']['verified'] == expect
        res[tag] = r
        print(tag, json.dumps(r), flush=True)
        json.dump(res, open(out_path, 'w'), indent=1)

    # 1. SAT control: base + lex only (no core clauses); confirm SAT with a solver model checked here.
    sat_cls = cls[:nbase + nlex]
    with Solver(name='cadical153', bootstrap_with=sat_cls) as s:
        ok = s.solve()
        model = s.get_model() if ok else None
    sat_conf = bool(ok) and model_satisfies(sat_cls, model)
    p_sat = os.path.join(SCR, 'ctrl_nocores.cnf')
    write_cnf(p_sat, nv, sat_cls)
    res['nocores_formula_SAT_model_checked'] = sat_conf
    checkers('main_proof_vs_SAT_nocores_cnf', p_sat, main_drat, False if sat_conf else None)

    # 2. drop the last core's orbit (its block is the file's tail); determine SAT/UNSAT by solver.
    k_last = per_core[-1]
    nl_cls = cls[:len(cls) - k_last]
    with Solver(name='cadical153', bootstrap_with=nl_cls) as s:
        ok = s.solve()
        model = s.get_model() if ok else None
    status = 'SAT(model checked)' if ok and model_satisfies(nl_cls, model) else ('UNSAT' if ok is False else 'SAT?')
    res['nolastcore_formula_status'] = status
    p_nl = os.path.join(SCR, 'ctrl_nolastcore.cnf')
    write_cnf(p_nl, nv, nl_cls)
    checkers('main_proof_vs_cnf_without_last_core', p_nl, main_drat, False if status.startswith('SAT(') else None)

    # 3. truncated proof (first 80% of lines) and a proof with 5000 lines removed from the middle.
    p_tr = os.path.join(SCR, 'ctrl_trunc80.drat')
    open(p_tr, 'w').write('\n'.join(proof_lines[:int(0.8 * len(proof_lines))]) + '\n')
    checkers('main_cnf_proof_truncated_80pct', main_cnf, p_tr, False)
    p_hole = os.path.join(SCR, 'ctrl_hole.drat')
    open(p_hole, 'w').write('\n'.join(proof_lines[:300000] + proof_lines[305000:]) + '\n')
    checkers('main_cnf_proof_lines_300000_305000_removed', main_cnf, p_hole, None)

    # 4. bogus first lemma: a unit literal that is NOT RUP under independent naive propagation.
    rng = random.Random(12345)
    bogus = None
    for _ in range(40):
        v = rng.randint(1, 4950)
        lit = v if rng.random() < 0.5 else -v
        if not naive_up_conflict(cls, [-lit]):
            bogus = lit
            break
    res['bogus_unit_lemma'] = bogus
    if bogus is not None:
        p_b = os.path.join(SCR, 'ctrl_bogus.drat')
        open(p_b, 'w').write(f'{bogus} 0\n' + '\n'.join(proof_lines) + '\n')
        checkers('main_cnf_bogus_nonRUP_unit_first', main_cnf, p_b, False)

    # 5. positive: the track's 20-core minimal CNF + proof
    p_mc = os.path.join(SCR, 'minimal.cnf')
    p_md = os.path.join(SCR, 'minimal.drat')
    subprocess.run(f'gzip -dc {TRACK}/proof/P4B11_B2_minimal.cnf.gz > {p_mc}', shell=True, check=True)
    subprocess.run(f'gzip -dc {TRACK}/proof/P4B11_B2_minimal.drat.gz > {p_md}', shell=True, check=True)
    checkers('minimal_cnf_minimal_proof', p_mc, p_md, True)

    # 6. positive + independent UNSAT evidence: fresh glucose4 proof of the main CNF
    t0 = time.time()
    with Solver(name='glucose4', bootstrap_with=cls, with_proof=True) as s:
        ok = s.solve()
        pr = s.get_proof() if ok is False else None
    res['glucose4_main'] = {'result': {True: 'SAT', False: 'UNSAT', None: '?'}[ok],
                            'seconds': round(time.time() - t0, 1), 'proof_lines': len(pr) if pr else 0}
    if pr:
        p_g = os.path.join(SCR, 'glucose4_main.drat')
        with open(p_g, 'w') as f:
            for line in pr:
                f.write(line.strip() + '\n')
        checkers('main_cnf_fresh_glucose4_proof', main_cnf, p_g, True)

    # 7. other solvers (not used by the track) on the main CNF
    for name in ('lingeling', 'cadical153', 'mergesat3'):
        try:
            t0 = time.time()
            with Solver(name=name, bootstrap_with=cls) as s:
                ok = s.solve()
            res[f'solve_{name}'] = {'result': {True: 'SAT', False: 'UNSAT', None: '?'}[ok],
                                    'seconds': round(time.time() - t0, 1)}
        except Exception as ex:  # solver not available in this pysat build
            res[f'solve_{name}'] = {'error': repr(ex)}
        print(name, res[f'solve_{name}'], flush=True)
        json.dump(res, open(out_path, 'w'), indent=1)
    json.dump(res, open(out_path, 'w'), indent=1)


if __name__ == '__main__':
    main()
