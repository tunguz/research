#!/usr/bin/env python3
"""Symmetrised column generation with Farley bounds (same loop as the families'
cg_sym.py main(), functions imported from it) for one configuration at G = I,
writing only into this folder.  Checkpoints after every iteration.
Usage: cgsym_one.py CFGFILE NAME minutes [node_budget]"""
import sys, os, json, time
sys.dont_write_bytecode = True
FAM = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/povm/families'
sys.path.insert(0, FAM)
import warnings; warnings.filterwarnings('ignore')
import fam_common as FC
import run_eval as RE
import cg_farley as CF
import cg_sym as CS
HERE = os.path.dirname(os.path.abspath(__file__))


def main():
    import povm_check as PC
    cfgfile, nm, minutes = sys.argv[1], sys.argv[2], float(sys.argv[3])
    budget = int(sys.argv[4]) if len(sys.argv) > 4 else 5000
    cfgs = {c['name']: c for c in json.load(open(os.path.join(FAM, 'data', cfgfile)))}
    al = FC.distinct_bases(RE.to_alice(cfgs[nm]['alice']))
    C = FC.Config(al); nb = len(C.words)
    t0 = time.time()
    perms = CS.symmetry_word_perms(C, None)
    cone = PC.Cone(C, None)
    cols = FC.maximal_masks(list(C.candidate_masks(include_free=False)) + [1 << i for i in range(nb)])
    tag = nm.replace(':', '_').replace('|', '-')
    logp = os.path.join(HERE, 'logs', 'cgsym_%s.log' % tag); outp = os.path.join(HERE, 'data', 'cgsym_%s.json' % tag)
    log = open(logp, 'w')
    print(json.dumps({'symmetries': len(perms), 'words': nb, 'init_cols': len(cols)}), file=log, flush=True)
    best_lb = 0.0; res = None
    for it in range(100000):
        val, mu = PC.lp_dual(cols, nb)
        best, bestT, U, nodes, exact = CF.price_best_first(C, mu, cone, budget)
        lb = float(mu.sum() / max(1.0, U)); best_lb = max(best_lb, lb)
        rec = {'iter': it, 'restricted_lp': float(val), 'price_best': float(best), 'price_upper': float(U), 'exact': exact,
               'farley_lb': lb, 'best_lb': best_lb, 'ncols': len(cols), 'time': round(time.time() - t0, 1)}
        print(json.dumps(rec), file=log, flush=True)
        res = {'name': nm, 'm': C.m, 'target': RE.target_for(C.m), 'symmetries': len(perms), 'restricted_lp': float(val),
               'best_lb': best_lb, 'complete': False, 'iters': it + 1, 'ncols': len(cols), 'time': rec['time']}
        if exact and best <= 1 + 1e-7:
            res.update({'complete': True, 'lp': float(val), 'best_lb': max(best_lb, float(val))})
            json.dump(res, open(outp, 'w'), indent=1)
            break
        json.dump(res, open(outp, 'w'), indent=1)
        if bestT is not None and best > 1 + 1e-7:
            c = RE.closure_of(cone, nb, bestT[1])
            cols = FC.maximal_masks(cols + [CS.apply_perm(c, wp) for wp in perms])
        if time.time() - t0 > minutes * 60:
            break
    k, sol = FC.milp_min_cover(cols, nb, time_limit=60)
    res.update({'int_upper': k, 'int_sizes': None if sol is None else sorted((FC.popcount(x) for x in sol), reverse=True)})
    json.dump(res, open(outp, 'w'), indent=1)
    print(json.dumps(res), flush=True)


if __name__ == '__main__':
    main()
