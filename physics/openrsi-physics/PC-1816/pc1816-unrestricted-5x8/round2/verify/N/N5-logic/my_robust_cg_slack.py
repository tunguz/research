#!/usr/bin/env python3
"""Robust column generation (track N, step 3): the fractional cover with ALL
word sets that are POVM-excludable at SOME G in W' (W' = Gell-Mann box of W
intersected with the exact constraints of the top-40 active words; W' contains
W).  Its value, and the Farley bound sum(mu)/max(1,U) of every round, is a
lower bound on the fractional POVM cover at EVERY G in W simultaneously,
hence on the number of Bob settings of any game at any state.
Seeds: the columns of the complete column generation at G = I (feasible at
I, which lies in W for these configurations).  NUMERICAL.
Usage: robust_cg.py lib i,j,... [seconds]  -> results/robust_<lib>_<idx>.json
"""
import json
import os
import sys
import time

for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[v] = '1'
HERE = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/anystate'
OUT = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

import numpy as np  # noqa: E402
import core  # noqa: E402
import fastcg as FG  # noqa: E402
import povm_check as PC  # noqa: E402
import wcover  # noqa: E402


def main():
    use_ipm = '--ipm' in sys.argv
    use_sym = '--sym' in sys.argv
    check = '--check' in sys.argv      # re-run without skip/lock; output results/check_robust_<tag>.json
    multi = '--multi' in sys.argv      # add up to 30 extra improving columns per pricing round
    lincuts = '--lincuts' in sys.argv  # W'' = Gell-Mann box + LINEAR cuts tr(H G) >= 0 (H in K(w)^*) added lazily
    topk = 40
    for a in sys.argv:
        if a.startswith('--topk='):
            topk = int(a.split('=')[1])
    argv = [a for a in sys.argv if a not in ('--ipm', '--sym', '--check', '--multi', '--lincuts') and not a.startswith('--topk=')]
    lib, idx = argv[1], [int(t) for t in argv[2].split(',')]
    secs = float(argv[3]) if len(argv) > 3 else 600
    tag = '%s_%s' % (lib, '-'.join(map(str, idx))) + ('_ipm' if use_ipm else '') + ('_sym' if use_sym else '') + ('_multi' if multi else '') + ('' if topk == 40 else '_a%d' % topk) + ('_lin' if lincuts else '')
    lock = os.path.join(OUT, 'logs', 'robust_%s.lock' % tag)
    if check:
        tag = 'check_slack1e-4_' + tag
    elif os.path.exists(os.path.join(OUT, 'results', 'robust_%s.json' % tag)) or os.path.exists(lock):
        print('skip (done or running elsewhere)', tag)
        return
    else:
        open(lock, 'w').write(str(os.getpid()))
    rec_in = None
    for l in open(os.path.join(HERE, 'results', 'classify.jsonl')):
        r = json.loads(l)
        if r['lib'] == lib and r['idx'] == idx:
            rec_in = r
    al = core.alice_from(lib, idx)
    geo = core.Geo(al)
    C = PC.Config(al)
    nb = len(C.words)
    T = 44 // len(idx)
    t0 = time.time()
    if rec_in.get('I_in_W'):
        cone = FG.FastCone(C, G=np.eye(3))
        res = FG.run_cg(C, cone, seconds=300, seed_proj=True)
        seed_point = 'I'
    else:
        Gc = np.array([[complex(*z) for z in row] for row in rec_in['G_lmin']])
        cone = FG.FastCone(C, G=Gc)
        res = FG.run_cg(C, cone, seconds=300)
        seed_point = 'max-lambda_min point of W'
    colsI = res.pop('cols')
    out = {'lib': lib, 'idx': idx, 'T': T, 'ipm_duals': use_ipm, 'symmetrised': use_sym, 'seed_point': seed_point, 'cover_seed_point': res['best_lb'],
           'cover_seed_point_complete': res['complete']}
    act, sc = wcover.active_words(geo, rec_in, topk=topk)
    sup = rec_in['supports']
    L = core.gellmann()
    box = [(L[k], -sup[2 * k + 1] - 1e-4, sup[2 * k] + 1e-4) for k in range(8)]
    rc = FG.FastCone(C, box=box, wgeo=geo, wwords=[] if lincuts else act)
    logf = open(os.path.join(OUT, 'logs', 'robust_%s.log' % tag), 'w')
    # column generation with LAZY WORD CUTS: a heavy column is accepted only if
    # its witness G (a point of the current outer approximation W'') lies in W;
    # otherwise the violated words are added to W'' and the pricing is redone.
    from cover import maximal_masks
    perms = []
    if use_sym:
        # monomial symmetries of the Alice configuration map W onto itself and an
        # accepted column (feasible at a witness G in W) to columns feasible at U G U^dag in W
        from cg_sym import apply_perm
        perms = FG.symmetry_perms(C, nroots=12)
    cols = maximal_masks([1 << i for i in range(nb)] + list(colsI))
    best_lb, hist, ncuts = 0.0, [], 0
    complete = False
    while time.time() - t0 < secs:
        val, mu = FG.lp_dual_ipm(cols, nb) if use_ipm else PC.lp_dual(cols, nb)
        coll = [] if multi else None
        best, bestT, U, nodes, exact = FG.price_deadline(C, mu, rc, 10 ** 7, deadline=t0 + secs, collect=coll)
        lb = float(mu.sum() / max(1.0, U))
        best_lb = max(best_lb, lb)
        rec = {'lp': float(val), 'best': float(best), 'U': float(U), 'exact': bool(exact), 'lb': lb, 'best_lb': best_lb,
               'nodes': nodes, 'nwords_Wpp': len(rc.wwords), 'nlincuts': len(rc.cuts), 'ncuts': ncuts, 't': round(time.time() - t0, 1)}
        hist.append(rec)
        print(json.dumps(rec), file=logf, flush=True)
        if best_lb > T + 0.05:
            break
        if exact and best <= 1 + 1e-7:
            complete = True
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
                        if mg < -1e-9:
                            viol.append((mg, wi, Hc))
                    else:
                        mg = core.word_margin(geo, Gw, wi)[0]
                        if mg < -1e-9:
                            viol.append((mg, wi, None))
        if viol:
            viol.sort(key=lambda t: t[0])
            if lincuts:
                for mg, wi, Hc in viol[:20]:
                    # tr(H G) >= 0 on K(w) (H in K(w)^*); keep a tiny slack for rounding safety
                    rc.cuts.append(core.DW * core.hvec(Hc))
            else:
                rc.wwords = list(rc.wwords) + [wi for _, wi, _ in viol[:20]]
            rc.cache = {}
            ncuts += 1
            continue
        newc = FG.closure(rc, nb, bestT[1])
        extra = []
        if multi and coll:
            # further improving columns met during the same pricing round (their witnesses
            # are points of W''; validity of the bound does not depend on them)
            seen = set()
            for wt, E in sorted(coll, key=lambda t: -t[0]):
                c = FG.closure(rc, nb, E)
                if c not in seen and c != newc:
                    seen.add(c)
                    extra.append(c)
                if len(extra) >= 30:
                    break
        allnew = [newc] + extra
        cols = maximal_masks(cols + allnew + [apply_perm(c, wp) for c in allnew for wp in perms])
    out['n_symmetries'] = len(perms)
    out['robust_cg'] = {'hist_tail': hist[-3:], 'iters': len(hist), 'complete': complete, 'ncuts': ncuts,
                        'nwords_Wpp': len(rc.wwords)}
    out['robust_lb_all_W'] = best_lb
    out['settled'] = bool(best_lb > T + 1e-6)
    out['time'] = round(time.time() - t0, 1)
    out['final_mu'] = [float(x) for x in mu]
    out['final_cols_hex'] = [hex(c) for c in cols]
    out['box'] = [[float(lo), float(hi)] for _, lo, hi in box]
    out['wwords_final'] = [int(w) for w in rc.wwords]
    out['hist_all'] = hist
    json.dump(out, open(os.path.join(OUT, 'results', ('%s.json' % tag) if check else ('robust_%s.json' % tag)), 'w'), indent=1)
    print(json.dumps({k: v for k, v in out.items() if k != 'robust_cg'}))


if __name__ == '__main__':
    main()
