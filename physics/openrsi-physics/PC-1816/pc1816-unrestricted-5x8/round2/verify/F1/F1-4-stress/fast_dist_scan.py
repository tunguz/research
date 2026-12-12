#!/usr/bin/env python3
"""Fast re-decision (direct Clarabel, no cvxpy) of the pool_wtest 'meetsW = False' verdicts
for EVERY closed >= 600 orbit whose uniform weight exceeds 1 (rank<3 ones skipped: they only
contain singular G, where no game exists).  Distance formulation:
   min t  s.t. (t, g1 - g2) in SOC(10), g1 in cone(elig T), tr g1 = 1,
               g2 in K(w) for all 108 words of W_A, tr g2 = 1.
Records the distance for each orbit; small distances are re-solved with SCS (cvxpy).
Usage: fast_dist_scan.py out.jsonl"""
import json
import os
import sys
import time

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import indep_pool_cert as IP  # noqa: E402
sys.path.insert(0, IP.LAND)
from fl_common import Setup, NW, bool_to_bits  # noqa: E402
import clarabel  # noqa: E402
from scipy import sparse  # noqa: E402


def soc4_rows(nx, o):
    A3 = np.zeros((4, nx))
    A3[0, o] = -1; A3[0, o + 1] = -1
    A3[1, o] = -1; A3[1, o + 1] = 1
    A3[2, o + 2] = -2
    A3[3, o + 3] = -2
    return A3


class DistProblem:
    def __init__(self, S, A):
        self.S = S
        self.wplanes = []
        for w in A:
            ps = []
            for x, o in enumerate(S.words[w]):
                s = S.C.slot.index((x, o))
                a = S.C.rays[s]
                ps.append([h for h, c_ in enumerate(S.plane_rays) if abs(abs(np.vdot(c_, a)) - 1) < 1e-8][0])
            self.wplanes.append(ps)

    def solve(self, E):
        S = self.S
        gl = [g for g in range(S.ng) if (E >> g) & 1]
        Ls = [g for g in gl if g < S.nl]
        Ps = [g - S.nl for g in gl if g >= S.nl]
        nE = len(Ls) + 4 * len(Ps)
        nW = sum(4 * len(ps) for ps in self.wplanes)
        # x = [t, g1(9), g2(9), xE, yW]
        o_g1, o_g2, o_E = 1, 10, 19
        o_W = o_E + nE
        nx = o_W + nW
        Z = []
        zb = []
        # g1 - M_E xE = 0
        ME = np.zeros((9, nE))
        if Ls:
            ME[:, :len(Ls)] = S.line_vec[Ls].T
        for q, p in enumerate(Ps):
            ME[:, len(Ls) + 4 * q: len(Ls) + 4 * q + 4] = S.plane_blocks[p]
        R = np.zeros((9, nx)); R[:, o_g1:o_g1 + 9] = np.eye(9); R[:, o_E:o_E + nE] = -ME
        Z.append(R); zb += [0.0] * 9
        off = o_W
        socs = []
        for ps in self.wplanes:
            Mw = np.zeros((9, 4 * len(ps)))
            for q, p in enumerate(ps):
                Mw[:, 4 * q:4 * q + 4] = S.plane_blocks[p]
                socs.append(off + 4 * q)
            R = np.zeros((9, nx)); R[:, o_g2:o_g2 + 9] = np.eye(9); R[:, off:off + 4 * len(ps)] = -Mw
            Z.append(R); zb += [0.0] * 9
            off += 4 * len(ps)
        r = np.zeros((1, nx)); r[0, o_g1:o_g1 + 3] = 1; Z.append(r); zb.append(1.0)
        r = np.zeros((1, nx)); r[0, o_g2:o_g2 + 3] = 1; Z.append(r); zb.append(1.0)
        rows = [np.vstack(Z)]
        b = [np.array(zb)]
        cones = [clarabel.ZeroConeT(len(zb))]
        if Ls:
            N = np.zeros((len(Ls), nx))
            for j in range(len(Ls)):
                N[j, o_E + j] = -1
            rows.append(N); b.append(np.zeros(len(Ls))); cones.append(clarabel.NonnegativeConeT(len(Ls)))
        for q in range(len(Ps)):
            rows.append(soc4_rows(nx, o_E + len(Ls) + 4 * q)); b.append(np.zeros(4)); cones.append(clarabel.SecondOrderConeT(4))
        for o in socs:
            rows.append(soc4_rows(nx, o)); b.append(np.zeros(4)); cones.append(clarabel.SecondOrderConeT(4))
        D = np.zeros((10, nx)); D[0, 0] = -1
        D[1:, o_g1:o_g1 + 9] = -np.eye(9); D[1:, o_g2:o_g2 + 9] = np.eye(9)
        rows.append(D); b.append(np.zeros(10)); cones.append(clarabel.SecondOrderConeT(10))
        Am = sparse.csc_matrix(np.vstack(rows))
        bb = np.concatenate(b)
        q = np.zeros(nx); q[0] = 1
        st = clarabel.DefaultSettings(); st.verbose = False
        st.tol_gap_abs = 1e-10; st.tol_gap_rel = 1e-10; st.tol_feas = 1e-10; st.max_iter = 400
        sol = clarabel.DefaultSolver(sparse.csc_matrix((nx, nx)), q, Am, bb, cones, st).solve()
        return str(sol.status), float(sol.x[0]) if sol.x is not None and len(sol.x) else None


def main():
    out = sys.argv[1]
    S = Setup()
    A = json.load(open(os.path.join(IP.LAND, 'w_map.jsonl.active.json')))
    DP = DistProblem(S, A)
    d = np.load(os.path.join(IP.LAND, 'closed_600.npz'))
    packed, sizes = d['packed'], d['sizes']
    y = IP.load_weights()
    yi = np.array([int(v * 2088) for v in y], dtype=np.int64)
    M = np.unpackbits(packed, axis=1)[:, :NW].astype(np.int64)
    cw = M @ yi
    wt = {}
    for line in open(os.path.join(IP.LAND, 'pool600_wtest.jsonl')):
        r = json.loads(line)
        wt[r['i']] = r
    # controls first: two meetsW True orbits must give ~0
    ctrl = [795, 127]
    cand = [i for i in range(len(sizes)) if wt[i].get('meetsW') is False and cw[i] > 2088 and wt[i].get('why') != 'rank<3']
    done = set()
    if os.path.exists(out):
        for line in open(out):
            done.add(json.loads(line)['i'])
    f = open(out, 'a')
    t0 = time.time()
    for c, i in enumerate(ctrl + cand):
        if i in done:
            continue
        T = bool_to_bits(np.unpackbits(packed[i])[:NW].astype(bool))
        st, dist = DP.solve(S.elig(T))
        rec = {'i': int(i), 'control': i in ctrl, 'size': int(sizes[i]), 'w2088': int(cw[i]), 'status': st, 'dist': dist}
        f.write(json.dumps(rec) + '\n'); f.flush()
        if c % 250 == 0:
            print(c, len(cand), rec, '%.0fs' % (time.time() - t0), flush=True)
    print('done %.0fs' % (time.time() - t0), flush=True)


if __name__ == '__main__':
    main()
