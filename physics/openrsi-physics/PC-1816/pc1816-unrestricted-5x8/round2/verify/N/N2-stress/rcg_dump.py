#!/usr/bin/env python3
"""Re-run track N's robust column generation (robust_cg.py --sym --multi
--lincuts logic, imported code, unchanged algorithm) and DUMP, at every
round, mu, the columns' LP value, the linear cuts and the box, so that the
Farley bound of the deciding round can be re-priced independently with the
generous distance test of stress_lib.GenCone.  Writes only into this folder.
Usage: rcg_dump.py lib i,j,.. seconds
"""
import json
import os
import sys
import time

for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[v] = '1'
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import stress_lib  # noqa: E402,F401  (sets sys.path)
import numpy as np  # noqa: E402
import core  # noqa: E402
import fastcg as FG  # noqa: E402
import povm_check as PC  # noqa: E402
import wcover  # noqa: E402
from cover import maximal_masks  # noqa: E402
from cg_sym import apply_perm  # noqa: E402


def main():
    lib, idx = sys.argv[1], [int(t) for t in sys.argv[2].split(',')]
    secs = float(sys.argv[3]) if len(sys.argv) > 3 else 900
    multi = '--nomulti' not in sys.argv
    lincuts = '--nolincuts' not in sys.argv
    tag = '%s_%s' % (lib, '-'.join(map(str, idx))) + ('' if lincuts else '_wordcuts')
    rec_in = None
    for l in open(os.path.join(stress_lib.ANY, 'results', 'classify.jsonl')):
        r = json.loads(l)
        if r['lib'] == lib and r['idx'] == idx:
            rec_in = r
    al = core.alice_from(lib, idx)
    geo = core.Geo(al)
    C = PC.Config(al)
    nb = len(C.words)
    T = 44 // len(idx)
    t0 = time.time()
    cone = FG.FastCone(C, G=np.eye(3))
    res = FG.run_cg(C, cone, seconds=300, seed_proj=True)
    colsI = res.pop('cols')
    sup = rec_in['supports']
    L = core.gellmann()
    box = [(L[k], -sup[2 * k + 1] - 1e-7, sup[2 * k] + 1e-7) for k in range(8)]
    act = [] if lincuts else wcover.active_words(geo, rec_in, topk=40)[0]
    rc = FG.FastCone(C, box=box, wgeo=geo, wwords=act)
    perms = FG.symmetry_perms(C, nroots=12)
    cols = maximal_masks([1 << i for i in range(nb)] + list(colsI))
    best_lb, ncuts = 0.0, 0
    dump = open(os.path.join(HERE, 'dump_%s.jsonl' % tag), 'w')
    while time.time() - t0 < secs:
        val, mu = PC.lp_dual(cols, nb)
        coll = [] if multi else None
        best, bestT, U, nodes, exact = FG.price_deadline(C, mu, rc, 10 ** 7, deadline=t0 + secs, collect=coll)
        lb = float(mu.sum() / max(1.0, U))
        improved = lb > best_lb
        best_lb = max(best_lb, lb)
        rec = {'lp': float(val), 'best': float(best), 'U': float(U), 'exact': bool(exact), 'lb': lb,
               'best_lb': best_lb, 'nodes': nodes, 'ncuts': ncuts, 'nlincuts': len(rc.cuts),
               't': round(time.time() - t0, 1)}
        if improved:
            rec['mu'] = [float(x) for x in mu]
            rec['cuts'] = [[float(x) for x in c] for c in rc.cuts]
            rec['box'] = [[float(lo), float(hi)] for _, lo, hi in box]
            rec['wwords'] = [int(w) for w in rc.wwords]
            rec['bestT'] = None if bestT is None else [list(bestT[0]), str(bestT[1])]
        print(json.dumps(rec), file=dump, flush=True)
        if best_lb > T + 0.05:
            break
        if exact and best <= 1 + 1e-7:
            best_lb = max(best_lb, float(val))
            break
        if bestT is None or best <= 1 + 1e-7:
            break
        Gw = rc.solve_G(bestT[1])
        viol = []
        if Gw is not None:
            Gw = (Gw + Gw.conj().T) / 2
            Gw = Gw / np.trace(Gw).real
            for wi in range(nb):
                if wi in rc.wwords:
                    continue
                if not core.word_test(geo, Gw, wi)[0]:
                    if lincuts:
                        mg, Hc, _ = core.word_margin_H(geo, Gw, wi)
                    else:
                        mg, Hc = core.word_margin(geo, Gw, wi)[0], None
                    if mg < -1e-9:
                        viol.append((mg, wi, Hc))
        if viol:
            viol.sort(key=lambda t: t[0])
            if lincuts:
                for mg, wi, Hc in viol[:20]:
                    rc.cuts.append(core.DW * core.hvec(Hc))
            else:
                rc.wwords = list(rc.wwords) + [wi for _, wi, _ in viol[:20]]
            rc.cache = {}
            ncuts += 1
            continue
        newc = FG.closure(rc, nb, bestT[1])
        extra, seen = [], set()
        for wt, E in sorted(coll or [], key=lambda t: -t[0]):
            c = FG.closure(rc, nb, E)
            if c not in seen and c != newc:
                seen.add(c)
                extra.append(c)
            if len(extra) >= 30:
                break
        allnew = [newc] + extra
        cols = maximal_masks(cols + allnew + [apply_perm(c, wp) for c in allnew for wp in perms])
    print(json.dumps({'final_best_lb': best_lb, 'time': round(time.time() - t0, 1)}), file=dump, flush=True)


if __name__ == '__main__':
    main()
