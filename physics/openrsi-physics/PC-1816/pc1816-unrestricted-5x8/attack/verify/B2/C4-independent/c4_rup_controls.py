#!/usr/bin/env python3
"""Controls for my RUP checker c4_rup (step 3).

negative: the track's minimal DRAT proof must be REJECTED on formulas that are satisfiable,
          namely the 20-core formula with the images of one core removed (k = 0, 13, 24);
          also on the full formula with the proof truncated before the top-level conflict.
positive: a pigeonhole formula PHP(6,5) refuted by a fresh pysat proof must be ACCEPTED.
"""
import gzip
import os
import pickle
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..'))
PROOF = os.path.join(ROOT, 'attack', 'exact', 'cegar4x11', 'proof', 'P4B11_B2_minimal.drat.gz')
SUB = [0, 1, 3, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 17, 18, 19, 20, 21, 23, 24]
TMP = os.path.join(HERE, 'tmp_controls')
_CACHE = {}


def write_cnf(path, cls, nv):
    with open(path, 'w') as f:
        f.write(f'p cnf {nv} {len(cls)}\n')
        for c in cls:
            f.write(' '.join(map(str, c)) + ' 0\n')


def run(cnf, proof_lines=None, proof_gz=None):
    exe = os.path.join(HERE, 'c4_rup')
    if proof_gz:
        if proof_gz not in _CACHE:
            _CACHE[proof_gz] = gzip.open(proof_gz, 'rt').read()
        r = subprocess.run([exe, cnf], input=_CACHE[proof_gz], capture_output=True, text=True)
    else:
        r = subprocess.run([exe, cnf], input=''.join(proof_lines), capture_output=True, text=True)
    last = [l for l in r.stdout.splitlines() if l.startswith('s ')]
    return r.returncode, (last[-1] if last else r.stdout[-300:] + r.stderr[-300:]), r.stdout


def main():
    os.makedirs(TMP, exist_ok=True)
    D = pickle.load(open(os.path.join(HERE, 'base_and_images.pkl'), 'rb'))
    base, imgs, nv = D['base'], D['img_clauses'], D['nv']
    results = []
    for k in (0, 13, 24):
        cls = list(base)
        for j in SUB:
            if j != k:
                cls += imgs[j]
        path = os.path.join(TMP, f'minus_core{k}.cnf')
        write_cnf(path, cls, nv)
        rc, s, out = run(path, proof_gz=PROOF)
        fail_line = [l for l in out.splitlines() if 'FAIL' in l]
        results.append({'control': f'negative: formula minus images of core {k} (SAT), track proof',
                        'expected': 'reject', 'rc': rc, 'verdict': s,
                        'detail': (fail_line[0][:120] if fail_line else '')})
        print(results[-1], flush=True)
        os.remove(path)
    # truncated proof on the full formula: keep lemmas strictly before the top-level conflict lemma
    lines = gzip.open(PROOF, 'rt').read().splitlines(keepends=True)
    keep, nadd = [], 0
    for l in lines:
        if not l.startswith('d'):
            nadd += 1
            if nadd >= 218027:
                break
        keep.append(l)
    rc, s, out = run(os.path.join(HERE, 'regen_minimal.cnf'), proof_lines=keep)
    results.append({'control': 'negative: full formula, proof truncated to lemmas 1..218026', 'expected': 'reject',
                    'rc': rc, 'verdict': s})
    print(results[-1], flush=True)
    # positive: PHP(6,5)
    from pysat.examples.genhard import PHP
    from pysat.solvers import Solver
    php = PHP(5)          # 6 pigeons, 5 holes
    with Solver(name='glucose3', bootstrap_with=php.clauses, with_proof=True) as s:
        assert s.solve() is False
        pr = s.get_proof()
    path = os.path.join(TMP, 'php.cnf')
    write_cnf(path, php.clauses, php.nv)
    rc, s2, out = run(path, proof_lines=[l.strip() + '\n' for l in pr])
    results.append({'control': 'positive: PHP(6,5) with glucose3 DRUP proof', 'expected': 'accept', 'rc': rc,
                    'verdict': s2, 'proof_lines': len(pr)})
    print(results[-1], flush=True)
    # negative: PHP(6,5) with one clause removed... still UNSAT? use satisfiable PHP(5,5) instead
    php2 = PHP(5, kval=1)
    path2 = os.path.join(TMP, 'php_sat.cnf')
    # PHP(5 holes, 5 pigeons) is SAT: drop the clauses of pigeon 6 from PHP(6,5)
    cls = [c for c in php.clauses if not (len(c) == 5 and all(v > 0 for v in c) and c == php.clauses[5])]
    write_cnf(path2, cls, php.nv)
    rc, s3, out = run(path2, proof_lines=[l.strip() + '\n' for l in pr])
    results.append({'control': 'negative: PHP(6,5) minus one pigeon clause (SAT) with the same proof', 'expected': 'reject',
                    'rc': rc, 'verdict': s3})
    print(results[-1], flush=True)
    import json
    ok = all((r['expected'] == 'reject') == (r['verdict'] != 's VERIFIED') for r in results)
    with open(os.path.join(HERE, 'rup_controls.json'), 'w') as f:
        json.dump({'results': results, 'all_as_expected': ok}, f, indent=1)
    print('ALL_AS_EXPECTED', ok)
    for fn in os.listdir(TMP):
        os.remove(os.path.join(TMP, fn))
    os.rmdir(TMP)


if __name__ == '__main__':
    main()
