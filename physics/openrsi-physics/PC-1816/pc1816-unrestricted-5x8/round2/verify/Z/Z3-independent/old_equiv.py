#!/usr/bin/env python3
"""Exact check of the 'old' labels: every class with a nonempty
evaluated_monomial_equiv list is checked EXACTLY (my own search, z3check.py)
to be monomially equivalent (optionally with conjugation) to the round-one
configuration(s) it names, whose float vectors are exact-ized into Q(w)^3
(vector times sqrt(k), rotated so that its first nonzero entry is an
Eisenstein integer, then rounded; residual < 1e-8 required).  Gaussian-integer
configurations (gauss*) are skipped (other field) and logged.  The round-one
verdict for each named configuration (res_queue1/2.jsonl) is recorded."""
import json
import math
import os
import sys
from fractions import Fraction as Fr

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import z3check as Z  # noqa: E402


def exactize(vf):
    v = [complex(*t) for t in vf]
    for k in range(1, 26):
        x = [t * math.sqrt(k) for t in v]
        i0 = max(range(3), key=lambda i: abs(x[i]))
        i0 = next(i for i in range(3) if abs(x[i]) > 1e-6)
        n = round(abs(x[i0]) ** 2)
        if n == 0 or abs(abs(x[i0]) ** 2 - n) > 1e-8:
            continue
        for e0 in Z.eis_of_norm(n):
            lam = Z.tofloat(e0) / x[i0]
            c = []
            res = 0.0
            for i in range(3):
                e, r = Z.round_eis(lam * x[i])
                c.append(e)
                res = max(res, r)
            if res < 1e-8:
                return c
    return None


def main():
    seeds = json.load(open(os.path.join(Z.FAM, 'seeds_eis21.json')))
    exs = [Z.exact_seed(s)[0] for s in seeds]
    classes = json.load(open(os.path.join(Z.PC, 'data', 'z6c_classes.json')))
    cfg = {}
    for fn in ('cfg_eis.json', 'cfg_mubF6.json', 'cfg_gauss.json'):
        for c in json.load(open(os.path.join(Z.FAM, fn))):
            cfg.setdefault(c['name'], c)
    verdict = {}
    for fn in ('res_queue1.jsonl', 'res_queue2.jsonl'):
        for line in open(os.path.join(Z.FAM, fn)):
            x = json.loads(line)
            verdict.setdefault(x['name'], x.get('verdict', 'W nonempty -> column generation (cg_state=%s)' % str(x.get('cg_state'))[:40]))
    out = {}
    n_ok = n_fail = n_skip = 0
    classes_with_exact_old = 0
    for C in classes:
        ev = C['evaluated_monomial_equiv']
        if not ev:
            continue
        seed, a, b, o = Z.parse_name(C['rep'])
        R = Z.dedup(Z.full_config(exs[seed], a, b)[0])
        recs = []
        any_ok = False
        for e in ev:
            nm = e['name']
            if nm.startswith('gauss'):
                recs.append({'name': nm, 'status': 'skipped (Gaussian field)', 'verdict': verdict.get(nm)})
                n_skip += 1
                continue
            al = cfg[nm]['alice']
            M = []
            bad = False
            for B in al:
                nb = []
                for v in B:
                    ve = exactize(v)
                    if ve is None:
                        bad = True
                        break
                    nb.append(ve)
                if bad:
                    break
                M.append(nb)
            if bad:
                recs.append({'name': nm, 'status': 'could not exactize', 'verdict': verdict.get(nm)})
                n_fail += 1
                continue
            for B in M:  # exact orthonormality check of the exact-ized bases
                for i in range(3):
                    for j in range(i + 1, 3):
                        assert Z.isz(Z.vdot(B[i], B[j])), nm
            M = Z.dedup(M)
            mp = Z.find_monomial_equiv(R, M)
            ok = mp is not None
            any_ok = any_ok or ok
            n_ok += ok
            n_fail += not ok
            recs.append({'name': nm, 'status': 'exact monomial equivalence' if ok else 'NOT FOUND', 'map': mp,
                         'verdict': verdict.get(nm)})
        classes_with_exact_old += any_ok
        out[C['class']] = {'rep': C['rep'], 'records': recs, 'any_exact': any_ok}
        print(C['class'], C['rep'], [(r['name'], r['status'], (r['verdict'] or '')[:28]) for r in recs], flush=True)
    summ = {'old_classes': len(out), 'classes_with_an_exact_equivalence': classes_with_exact_old,
            'equivalences_ok': n_ok, 'equivalences_failed': n_fail, 'skipped_gauss': n_skip}
    print(summ)
    json.dump({'summary': summ, 'classes': {str(k): v for k, v in out.items()}},
              open(os.path.join(Z.OUT, 'old_equiv_results.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
