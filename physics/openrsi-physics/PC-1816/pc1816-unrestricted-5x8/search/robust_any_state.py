#!/usr/bin/env python3
"""Any-state test with a weighting made robust over sampled admissible states:
pool the POVM columns generated at the W extreme points and centroid, take the
LP dual mu over the pooled columns, then search for a target of weight
>= mu_total/8 feasible for SOME G in W (exact W constraints)."""
import os, sys, time, warnings
from multiprocessing import Pool
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
warnings.filterwarnings('ignore')


def cg_job(arg):
    warnings.filterwarnings('ignore')
    import library_sweep as LS, povm_check as PC
    lib, idx, Gre, Gim = arg
    LS.init(lib)
    alice = [[LS.RAYS[i] for i in LS.BASES[b]] for b in idx]
    G = np.array(Gre) + 1j * np.array(Gim); G = (G + G.conj().T) / 2
    t, done, cols = PC.column_generation(alice, G=3 * G / np.trace(G).real, verbose=False, return_cols=True)
    return t, cols


def main():
    import library_sweep as LS, povm_check as PC, state_probe as SP
    from evaluator import Config
    from cover import maximal_masks
    lib = sys.argv[1]; idx = tuple(int(t) for t in sys.argv[2].split(','))
    LS.init(lib)
    alice = [[LS.RAYS[i] for i in LS.BASES[b]] for b in idx]
    pts = SP.extreme_points(alice); pts.append(sum(pts) / len(pts))
    with Pool(len(pts)) as P:
        res = P.map(cg_job, [(lib, idx, Q.real.tolist(), Q.imag.tolist()) for Q in pts])
    cols = maximal_masks([c for _, cs in res for c in cs])
    C = Config(alice)
    tstar, mu = PC.lp_dual(cols, len(C.words))
    tau = mu.sum() / 8
    print('fixed-state covers', sorted(round(t, 3) for t, _ in res), '; pooled columns', len(cols), '; robust mu total %.4f, threshold %.4f' % (mu.sum(), tau), flush=True)
    t = time.time()
    cone = PC.Cone(C, None, anyG=True)
    found, nodes = PC.heavy_feasible_targets(C, mu, cone, tau)
    print('exact-W heavy-target search: nodes %d, SDPs %d, %.0fs ->' % (nodes, len(cone.cache), time.time() - t),
          'feasible heavy target (inconclusive)' if found else 'NO 8-setting game for any shared state')




def cutting_plane(lib, idx, max_rounds=40):
    """Alternate: (a) robust mu over pooled columns, (b) exact-W search for a
    heavy target and the state G* making it feasible, (c) column generation
    at G*; stop when no heavy target exists (certificate for all states) or
    when the fixed-state cover at G* drops to <= 8 (lead)."""
    import library_sweep as LS, povm_check as PC, state_probe as SP
    from evaluator import Config
    from cover import maximal_masks
    LS.init(lib)
    alice = [[LS.RAYS[i] for i in LS.BASES[b]] for b in idx]
    C = Config(alice)
    pts = SP.extreme_points(alice); pts.append(sum(pts) / len(pts))
    with Pool(len(pts)) as P:
        res = P.map(cg_job, [(lib, idx, Q.real.tolist(), Q.imag.tolist()) for Q in pts])
    cols = maximal_masks([c for _, cs in res for c in cs])
    for Q in pts:   # make the pooled weighting dual-feasible at every sampled state
        _, _, cols = PC.column_generation(alice, G=3 * Q / np.trace(Q).real, verbose=False,
                                          return_cols=True, init_cols=cols, max_iter=400)
    print('pool after warm start: %d columns' % len(cols), flush=True)
    for rnd in range(max_rounds):
        tstar, mu = PC.lp_dual(cols, len(C.words))
        tau = mu.sum() / 8
        cone = PC.Cone(C, None, anyG=True)
        found, nodes = PC.heavy_feasible_targets(C, mu, cone, tau, max_found=25)
        if not found:
            print('round %d: robust mu total %.4f; no heavy target feasible for any admissible state -> NO 8-setting game for any shared state' % (rnd, mu.sum()), flush=True)
            return 'ok'
        T, wT, E = found[0]
        Gs = cone.Gfound[E]
        tG, done, newcols = PC.column_generation(alice, G=3 * Gs / np.trace(Gs).real, verbose=False,
                                                 return_cols=True, init_cols=cols, max_iter=400)
        pur = float(np.real(np.trace(Gs @ Gs)))
        print('round %d: mu total %.4f, heavy target %s weight %.3f feasible at G* (purity %.5f); fractional POVM cover at G* = %.3f'
              % (rnd, mu.sum(), T, wT, pur, tG), flush=True)
        if tG <= 8 + 1e-6:
            print('LEAD: fixed-state fractional cover <= 8 at G*', Gs)
            return 'lead'
        # cutting planes: every heavy target's own column (each valid at its G*)
        extra = []
        for (_, _, Ef) in found:
            clo = (1 << len(C.words)) - 1
            for g in range(len(cone.masks)):
                if (Ef >> g) & 1:
                    clo &= cone.masks[g]
            extra.append(clo)
        print('   added %d target columns' % len(extra), flush=True)
        cols = maximal_masks(cols + newcols + extra)
    return 'undecided'


if __name__ == '__main__':
    if len(sys.argv) > 3 and sys.argv[3] == 'cut':
        print(cutting_plane(sys.argv[1], tuple(int(t) for t in sys.argv[2].split(','))))
    else:
        main()
