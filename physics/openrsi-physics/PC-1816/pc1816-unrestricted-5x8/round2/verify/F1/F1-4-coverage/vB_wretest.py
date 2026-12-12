#!/usr/bin/env python3
"""F1-4 audit, job B: re-test the W_A-meeting decisions of pool600_wtest.jsonl.
(1) feasibility at G = I/3 of all 6533 orbit representatives (I/3 is fixed by the
    whole group, so this is orbit-invariant); any feasible one must be among the 27
    pool orbits.
(2) a second-opinion SLACK formulation for the non-decisive / low-accuracy cases
    (AlmostPrimalInfeasible, InsufficientProgress) and then, as time permits, for
    every other declared-infeasible orbit (largest first):
        min t  s.t.  Tr G = 1, G in cone(elig T) (exact),
                     ||G - K_k|| <= t, K_k in K(w_k) for the 108 W_A words.
    t* ~ 0 means R(T) meets W_A (misclassified); t* clearly > 0 confirms.
Numerical (Clarabel).  Checkpointed JSONL.  Writes only into this folder."""
import os, sys, json, time
os.environ.setdefault('OMP_NUM_THREADS', '1')
os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
os.environ.setdefault('VECLIB_MAXIMUM_THREADS', '1')
import numpy as np

LAND = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/fourier/landscape'
OUT = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, LAND)
from fl_common import Setup, NW, bits_to_bool, bool_to_bits, popcount, FastCone, herm_vec, vec_herm  # noqa


def word_planes(S, w):
    C = S.C
    Ps = []
    for x, o in enumerate(S.words[w]):
        s = C.slot.index((x, o))
        a = C.rays[s]
        for h, c_ in enumerate(S.plane_rays):
            if abs(abs(np.vdot(c_, a)) - 1) < 1e-8:
                Ps.append(h)
                break
    return Ps


def slack_solve(S, E, word_plane_lists, max_iter=500):
    import clarabel
    from scipy import sparse
    gl = [g for g in range(S.ng) if (E >> g) & 1]
    Ls = [g for g in gl if g < S.nl]
    Ps = [g - S.nl for g in gl if g >= S.nl]
    nE = len(Ls) + 4 * len(Ps)
    nW = sum(4 * len(p) for p in word_plane_lists)
    nx = 1 + 9 + nE + nW          # t, g, xE, z
    it, ig, iE = 0, 1, 10
    iz = 10 + nE
    zr, zb = [], []
    r = np.zeros(nx); r[ig:ig + 3] = 1.0; zr.append(r); zb.append(1.0)
    ME = np.zeros((9, nE))
    if Ls:
        ME[:, :len(Ls)] = S.line_vec[Ls].T
    for q, p in enumerate(Ps):
        ME[:, len(Ls) + 4 * q: len(Ls) + 4 * q + 4] = S.plane_blocks[p]
    R = np.zeros((9, nx)); R[:, ig:ig + 9] = np.eye(9); R[:, iE:iE + nE] = -ME
    zr.extend(list(R)); zb.extend([0.0] * 9)
    Arows = [np.array(zr)]; b = [np.array(zb)]
    import clarabel as cl
    cones = [cl.ZeroConeT(len(zb))]
    # nonneg line coefs
    if Ls:
        A2 = np.zeros((len(Ls), nx))
        for j in range(len(Ls)):
            A2[j, iE + j] = -1.0
        Arows.append(A2); b.append(np.zeros(len(Ls))); cones.append(cl.NonnegativeConeT(len(Ls)))

    def soc4(o):
        A3 = np.zeros((4, nx))
        A3[0, o] = -1; A3[0, o + 1] = -1
        A3[1, o] = -1; A3[1, o + 1] = 1
        A3[2, o + 2] = -2
        A3[3, o + 3] = -2
        return A3
    for q in range(len(Ps)):
        Arows.append(soc4(iE + len(Ls) + 4 * q)); b.append(np.zeros(4)); cones.append(cl.SecondOrderConeT(4))
    off = iz
    for pl in word_plane_lists:
        Mk = np.zeros((9, 4 * len(pl)))
        for q, p in enumerate(pl):
            Mk[:, 4 * q:4 * q + 4] = S.plane_blocks[p]
        # (t, g - Mk z) in SOC(10):  s = b - A x ;  s0 = t -> A row = -e_t ; s_1.. = g - Mk z -> A = -I_g + Mk
        A4 = np.zeros((10, nx))
        A4[0, it] = -1.0
        A4[1:, ig:ig + 9] = -np.eye(9)
        A4[1:, off:off + 4 * len(pl)] = Mk
        Arows.append(A4); b.append(np.zeros(10)); cones.append(cl.SecondOrderConeT(10))
        for q in range(len(pl)):
            Arows.append(soc4(off + 4 * q)); b.append(np.zeros(4)); cones.append(cl.SecondOrderConeT(4))
        off += 4 * len(pl)
    A = sparse.csc_matrix(np.vstack(Arows)); bb = np.concatenate(b)
    q = np.zeros(nx); q[it] = 1.0
    st = cl.DefaultSettings(); st.verbose = False; st.max_iter = max_iter
    st.tol_gap_abs = 1e-10; st.tol_gap_rel = 1e-10; st.tol_feas = 1e-10
    sol = cl.DefaultSolver(sparse.csc_matrix((nx, nx)), q, A, bb, cones, st).solve()
    status = str(sol.status)
    if sol.x is None or not len(sol.x):
        return status, None, None
    G = vec_herm(np.array(sol.x[ig:ig + 9]))
    return status, float(sol.x[it]), G


def main():
    t0 = time.time()
    tmax = float(sys.argv[1]) if len(sys.argv) > 1 else 1500.0
    S = Setup()
    A = json.load(open(os.path.join(LAND, 'w_map.jsonl.active.json')))
    wpl = [word_planes(S, w) for w in A]
    d = np.load(os.path.join(LAND, 'closed_600.npz'))
    packed, sizes = d['packed'], d['sizes']
    recs = {}
    for l in open(os.path.join(LAND, 'pool600_wtest.jsonl')):
        r = json.loads(l); recs[r['i']] = r
    pool27 = set(np.unpackbits(r)[:NW].astype(bool).tobytes() for r in np.load(os.path.join(LAND, 'pool_big600.npz'))['packed'])
    Ts = [bool_to_bits(np.unpackbits(packed[i])[:NW].astype(bool)) for i in range(len(sizes))]
    in27 = [np.unpackbits(packed[i])[:NW].astype(bool).tobytes() in pool27 for i in range(len(sizes))]
    summ = {}
    # (0) I/3 in W_A and in W
    fcI = FastCone(S, np.eye(3))
    summ['I3_all_words_excludable'] = all(fcI.feasible(S.elig_word[w]) for w in range(NW))
    # (1) feasibility at I/3 of all reps
    feasI = [bool(fcI.feasible(S.elig(T))) for T in Ts]
    summ['reps_feasible_at_I3'] = int(sum(feasI))
    summ['reps_feasible_at_I3_not_in_pool27'] = [int(i) for i in range(len(Ts)) if feasI[i] and not in27[i]]
    summ['pool27_reps_not_feasible_at_I3'] = [int(i) for i in range(len(Ts)) if in27[i] and not feasI[i]]
    summ['t_I3_s'] = round(time.time() - t0, 1)
    print('I3', summ, flush=True)
    json.dump(summ, open(os.path.join(OUT, 'vB_summary.json'), 'w'), indent=1)
    # (2) slack formulation
    outp = os.path.join(OUT, 'vB_slack.jsonl')
    done = set()
    if os.path.exists(outp):
        for l in open(outp):
            done.add(json.loads(l)['i'])
    unc = [i for i in range(len(Ts)) if recs[i].get('status') in ('AlmostPrimalInfeasible', 'InsufficientProgress', 'AlmostSolved')]
    rest = [i for i in np.argsort(-sizes) if recs[int(i)].get('status') == 'PrimalInfeasible']
    order = unc + [int(i) for i in rest]
    f = open(outp, 'a')
    n = 0
    for i in order:
        if i in done:
            continue
        E = S.elig(Ts[i])
        st, t, G = slack_solve(S, E, wpl)
        rec = {'i': int(i), 'size': int(sizes[i]), 'orig_status': recs[i].get('status'), 'slack_status': st, 't': t,
               'in_pool27': bool(in27[i])}
        if t is not None and t < 1e-5 and G is not None:
            # G found in R(T) cap W_A (approx): is it in W?  test all words at G
            ev = np.linalg.eigvalsh(G)
            rec['eig'] = ev.tolist()
            if ev.min() > 1e-6:
                fc = FastCone(S, 3 * G / np.trace(G).real, tol=1e-6)
                rec['unexcludable_at_G'] = sum(1 for w in range(NW) if not fc.feasible(S.elig_word[w]))
                rec['T_feasible_at_G'] = bool(fc.feasible(E))
            rec['G'] = [[[float(z.real), float(z.imag)] for z in row] for row in G]
        f.write(json.dumps(rec) + '\n'); f.flush()
        n += 1
        if n % 100 == 0:
            print(n, rec['size'], rec['orig_status'], st, t, '%.0fs' % (time.time() - t0), flush=True)
        if time.time() - t0 > tmax:
            print('time cap reached after', n, flush=True)
            break
    summ['slack_tested'] = len(done) + n
    summ['slack_order_total'] = len(order)
    summ['time_s'] = round(time.time() - t0, 1)
    json.dump(summ, open(os.path.join(OUT, 'vB_summary.json'), 'w'), indent=1)
    print('DONE', summ, flush=True)


if __name__ == '__main__':
    main()
