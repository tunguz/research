#!/usr/bin/env python3
"""C5 check B: discrimination of the two RUP checkers (drup_check, indep_rup.py) -- own code builds the inputs.
 1. no-closure CNFs (all 'closure:*' sections removed) for P4B11_M1 and P3Ball_coinc_M1; SAT-check them with
    CaDiCaL (pysat) and verify the model against every clause with own code (if SAT, any sound checker must
    reject every refutation of it).
 2. run drup_check and indep_rup.py on (no-closure CNF, original proof), in both cross combinations.
 3. own independent RUP checker (two-watched-literal unit propagation, written here) finds the first non-RUP
    lemma; compare with the checkers.
 4. extra corruptions of the valid P3Ball_coinc_M1 proof (truncation before the conflict, a bogus unit lemma
    inserted first, one literal dropped from a late lemma): both checkers vs own checker.
Writes b_rup_controls.json."""
import gzip
import json
import os
import subprocess
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import c5util as U

DRUP = os.path.join(U.TRACK, 'drup_check')
INDEP = os.path.join(U.TRACK, 'indep_rup.py')


class RUP:
    """own forward RUP checker; deletions ignored (monotone)."""

    def __init__(self, clauses):
        self.val = {}
        self.watch = {}
        self.cls = []
        self.trail = []
        self.qhead = 0
        self.conflict = False
        for c in clauses:
            self.add(c)

    def v(self, l):
        return self.val.get(l, 0)

    def assign(self, l):
        self.val[l] = 1
        self.val[-l] = -1
        self.trail.append(l)

    def propagate(self):
        while self.qhead < len(self.trail):
            p = self.trail[self.qhead]
            self.qhead += 1
            fl = -p
            ws = self.watch.get(fl, [])
            keep = []
            confl = False
            i = 0
            while i < len(ws):
                ci = ws[i]
                i += 1
                c = self.cls[ci]
                if c[0] == fl:
                    c[0], c[1] = c[1], c[0]
                if self.v(c[0]) == 1:
                    keep.append(ci)
                    continue
                moved = False
                for k in range(2, len(c)):
                    if self.v(c[k]) != -1:
                        c[1], c[k] = c[k], c[1]
                        self.watch.setdefault(c[1], []).append(ci)
                        moved = True
                        break
                if moved:
                    continue
                keep.append(ci)
                if self.v(c[0]) == -1:
                    keep.extend(ws[i:])
                    confl = True
                    break
                self.assign(c[0])
            self.watch[fl] = keep
            if confl:
                return True
        return False

    def add(self, c):
        if self.conflict:
            return
        c = list(dict.fromkeys(c))
        if any(-l in c for l in c):
            return
        if any(self.v(l) == 1 for l in c):
            return
        un = [l for l in c if self.v(l) == 0]
        if not un:
            self.conflict = True
            return
        if len(un) == 1:
            self.assign(un[0])
            if self.propagate():
                self.conflict = True
            return
        rest = [l for l in c if self.v(l) != 0]
        cc = un + rest
        self.cls.append(cc)
        ci = len(self.cls) - 1
        self.watch.setdefault(cc[0], []).append(ci)
        self.watch.setdefault(cc[1], []).append(ci)

    def is_rup(self, c):
        saved = len(self.trail)
        conf = False
        for l in c:
            if self.v(l) == 1:
                conf = True
                break
            if self.v(l) == 0:
                self.assign(-l)
        if not conf:
            conf = self.propagate()
        for l in self.trail[saved:]:
            del self.val[l]
            del self.val[-l]
        del self.trail[saved:]
        self.qhead = saved
        return conf


def lemmas(path):
    op = gzip.open if path.endswith('.gz') else open
    with op(path, 'rt') as f:
        for line in f:
            s = line.split()
            if not s or s[0] in ('c',):
                continue
            if s[0] == 'd':
                yield ('d', [int(t) for t in s[1:-1]])
            else:
                yield ('a', [int(t) for t in s[:-1]])


def own_check(cnf_clauses, proof_path, max_lemmas=None, time_limit=600):
    t0 = time.time()
    R = RUP(cnf_clauses)
    if R.conflict:
        return {'status': 'VERIFIED (input conflict)', 'lemmas': 0}
    n = 0
    for kind, c in lemmas(proof_path):
        if kind == 'd':
            continue
        n += 1
        c = list(dict.fromkeys(c))
        if any(-l in c for l in c):
            continue
        if not R.is_rup(c):
            return {'status': 'NOT VERIFIED', 'first_non_rup_lemma_index': n, 'lemma': c[:20],
                    'seconds': round(time.time() - t0, 1)}
        R.add(c)
        if R.conflict:
            return {'status': 'VERIFIED', 'conflict_at_lemma': n, 'seconds': round(time.time() - t0, 1)}
        if max_lemmas and n >= max_lemmas or time.time() - t0 > time_limit:
            return {'status': 'stopped', 'lemmas': n, 'seconds': round(time.time() - t0, 1)}
    return {'status': 'NOT VERIFIED (no conflict at end)', 'lemmas': n, 'seconds': round(time.time() - t0, 1)}


def run(cmd, timeout=900):
    t0 = time.time()
    try:
        r = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout)
        lines = (r.stdout.strip().splitlines() or [''])
        return {'rc': r.returncode, 'tail': lines[-3:], 'seconds': round(time.time() - t0, 1)}
    except subprocess.TimeoutExpired:
        return {'rc': None, 'tail': ['TIMEOUT'], 'seconds': timeout}


def sat_check(clauses):
    from pysat.solvers import Solver
    t0 = time.time()
    with Solver(name='cadical195', bootstrap_with=clauses) as s:
        r = s.solve()
        model = s.get_model() if r else None
    ok = None
    if model is not None:
        tv = set(model)
        ok = all(any(l in tv for l in c) for c in clauses)
    return {'sat': r, 'model_satisfies_all_clauses_own_check': ok, 'seconds': round(time.time() - t0, 1)}


def main():
    out = {}
    env_ok = os.environ.get('OMP_NUM_THREADS') == '1'
    for tag, name in [('P4B11', 'P4B11_M1'), ('P3coinc', 'P3Ball_coinc_M1')]:
        src = os.path.join(U.PROOF, name)
        cl = U.read_cnf(src + '.cnf.gz')
        secs = json.load(open(src + '.sections.json'))
        keep = []
        pos = 0
        for s, n in secs:
            if not s.startswith('closure:'):
                keep += cl[pos:pos + n]
            pos += n
        nv = U.header_nv(src + '.cnf.gz')
        p = os.path.join(U.TMP, f'B_noclosure_{tag}.cnf.gz')
        U.write_cnf(p, keep, nv)
        d = {'input_clauses_kept': len(keep), 'removed': len(cl) - len(keep)}
        d['sat_check_noclosure'] = sat_check(keep)
        print(tag, d, flush=True)
        d['drup_check_noclosure'] = run([DRUP, p, src + '.drat.gz'])
        print(tag, 'drup', d['drup_check_noclosure'], flush=True)
        d['indep_rup_noclosure'] = run([U.PY, INDEP, p, src + '.drat.gz', '--time-limit', '300'])
        print(tag, 'indep', d['indep_rup_noclosure'], flush=True)
        d['own_rup_noclosure'] = own_check(keep, src + '.drat.gz', time_limit=300)
        print(tag, 'own', d['own_rup_noclosure'], flush=True)
        out[tag] = d
    # corruptions of the valid P3 coincident proof
    src = os.path.join(U.PROOF, 'P3Ball_coinc_M1')
    cl = U.read_cnf(src + '.cnf.gz')
    allp = list(lemmas(src + '.drat.gz'))
    own_valid = own_check(cl, src + '.drat.gz')
    out['P3coinc_valid_own'] = own_valid
    print('valid own', own_valid, flush=True)
    kconf = own_valid.get('conflict_at_lemma')

    def write_proof(path, items):
        with gzip.open(path, 'wt') as f:
            for kind, c in items:
                f.write(('d ' if kind == 'd' else '') + ' '.join(map(str, c)) + ' 0\n')
    corr = {}
    # (a) truncation: keep the proof up to (not including) the conflict-reaching addition lemma
    items, n = [], 0
    for kind, c in allp:
        if kind == 'a':
            n += 1
            if n >= kconf:
                break
        items.append((kind, c))
    corr['truncated_before_conflict'] = items
    # (b) bogus unit lemma first: a variable unassigned after top-level propagation, whose unit is not RUP
    R = RUP(cl)
    nv = U.header_nv(src + '.cnf.gz')
    bogus = None
    for x in range(1, nv + 1):
        if R.v(x) == 0 and not R.is_rup([x]):
            bogus = x
            break
    corr['bogus_unit_first'] = [('a', [bogus])] + allp
    # (c) drop one literal from a late addition lemma (lemma index kconf-1 of length >= 2) -- may or may not stay RUP
    items, n, done = [], 0, None
    for kind, c in allp:
        if kind == 'a':
            n += 1
            if done is None and n >= max(1, kconf - 200) and len(c) >= 2:
                c = c[1:]
                done = n
        items.append((kind, c))
    corr['dropped_literal_late_lemma'] = items
    res = {}
    for k, items in corr.items():
        p = os.path.join(U.TMP, f'B_P3coinc_{k}.drat.gz')
        write_proof(p, items)
        res[k] = {'drup_check': run([DRUP, src + '.cnf.gz', p]),
                  'indep_rup': run([U.PY, INDEP, src + '.cnf.gz', p]),
                  'own': own_check(cl, p)}
        if k == 'bogus_unit_first':
            res[k]['bogus_literal'] = bogus
        if k == 'dropped_literal_late_lemma':
            res[k]['modified_lemma_index'] = done
        print(k, res[k], flush=True)
    out['P3coinc_corruptions'] = res
    out['threads_env_ok'] = env_ok
    json.dump(out, open(os.path.join(U.OUT, 'b_rup_controls.json'), 'w'), indent=1)
    print('done')


if __name__ == '__main__':
    main()
