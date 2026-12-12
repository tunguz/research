#!/usr/bin/env python3
"""Independent infeasibility re-check (verifier F1-1).

For a generator set E (lines + planes of the Fourier configuration) decide
whether cone(E) meets W_A = {G : Tr G = 1, G in C({w}) for the 108 W_A words}.
Own formulation (differs from the track's): per-word slack
    s* = min_{G in cone(E), Tr G = 1}  max_{w in A} dist_F(G, C({w}))
(raw-coordinate Euclidean distance, not the Frobenius isometry), solved with
the Clarabel direct API.  s* = 0 iff cone(E) meets W_A; s* > 0 certifies
(numerically) that it misses.  Usage:
    ind_socp.py mode infile outfile [nworkers]
mode 'track'  : infile = track nomeet.jsonl (track generator indices, mapped)
mode 'mine'   : infile = JSON list of my generator index lists
"""
import json, os, sys, time
import numpy as np


def hvec(M):
    return np.array([M[0, 0].real, M[1, 1].real, M[2, 2].real,
                     M[0, 1].real, M[0, 2].real, M[1, 2].real,
                     M[0, 1].imag, M[0, 2].imag, M[1, 2].imag])


class Builder:
    def __init__(self, C, Awords):
        self.C = C
        self.A = Awords
        self.Lv = np.array([hvec(np.outer(v, v.conj())) for v in C.lines]).T      # 9 x nl
        self.Pb = []
        for B in C.plane_basis:
            b1, b2 = B[:, 0], B[:, 1]
            cols = [hvec(np.outer(b1, b1.conj())), hvec(np.outer(b2, b2.conj())),
                    hvec(np.outer(b1, b2.conj()) + np.outer(b2, b1.conj())),
                    hvec(1j * (np.outer(b1, b2.conj()) - np.outer(b2, b1.conj())))]
            self.Pb.append(np.array(cols).T)                                     # 9 x 4
        # per-word generator lists
        self.word_gens = []
        for w in Awords:
            i = C.widx[tuple(w)]
            Ls = [g for g in range(C.nl) if C.hit[g, i]]
            Ps = [3 * x + w[x] for x in range(7)]
            self.word_gens.append((Ls, Ps))

    def block(self, Ls, Ps):
        M = np.zeros((9, len(Ls) + 4 * len(Ps)))
        if Ls:
            M[:, :len(Ls)] = self.Lv[:, Ls]
        for q, p in enumerate(Ps):
            M[:, len(Ls) + 4 * q: len(Ls) + 4 * q + 4] = self.Pb[p]
        return M

    def solve(self, E, tol=1e-9):
        import clarabel
        from scipy import sparse
        C = self.C
        LsE = [g for g in E if g < C.nl]
        PsE = [g - C.nl for g in E if g >= C.nl]
        blocks = [(LsE, PsE)] + self.word_gens
        mats = [self.block(L, P) for (L, P) in blocks]
        sizes = [M.shape[1] for M in mats]
        offs = np.concatenate([[9], 9 + np.cumsum(sizes)])
        nz = int(offs[-1])
        ns = nz                      # index of s
        nx = nz + 1
        rows, cols, vals, b, cones = [], [], [], [], []
        r = 0

        def add(rr, cc, vv):
            rows.append(rr); cols.append(cc); vals.append(vv)
        # zero cone: trace = 1 ; g - M_E z_E = 0
        add(r, 0, 1.0); add(r, 1, 1.0); add(r, 2, 1.0); b.append(1.0); r += 1
        M0 = mats[0]
        for k in range(9):
            add(r, k, 1.0)
            for j in np.nonzero(np.abs(M0[k]) > 1e-15)[0]:
                add(r, int(offs[0] + j), -M0[k, j])
            b.append(0.0); r += 1
        nzero = r
        # nonneg: all line coefficients
        nn = 0
        for bi, (L, P) in enumerate(blocks):
            for q in range(len(L)):
                add(r, int(offs[bi] + q), -1.0); b.append(0.0); r += 1; nn += 1
        cones.append(clarabel.ZeroConeT(nzero))
        cones.append(clarabel.NonnegativeConeT(nn))
        # SOC4 for all plane blocks
        T4 = np.array([[1, 1, 0, 0], [1, -1, 0, 0], [0, 0, 2, 0], [0, 0, 0, 2]], dtype=float)
        for bi, (L, P) in enumerate(blocks):
            for q in range(len(P)):
                base = int(offs[bi] + len(L) + 4 * q)
                for i in range(4):
                    for j in range(4):
                        if T4[i, j] != 0:
                            add(r + i, base + j, -T4[i, j])
                    b.append(0.0)
                r += 4
                cones.append(clarabel.SecondOrderConeT(4))
        # SOC10 per word: (s, g - M_w z_w)
        for bi in range(1, len(blocks)):
            M = mats[bi]
            add(r, ns, -1.0); b.append(0.0)
            for k in range(9):
                add(r + 1 + k, k, -1.0)
                for j in np.nonzero(np.abs(M[k]) > 1e-15)[0]:
                    add(r + 1 + k, int(offs[bi] + j), M[k, j])
                b.append(0.0)
            r += 10
            cones.append(clarabel.SecondOrderConeT(10))
        Am = sparse.csc_matrix((vals, (rows, cols)), shape=(r, nx))
        q = np.zeros(nx); q[ns] = 1.0
        Pm = sparse.csc_matrix((nx, nx))
        st = clarabel.DefaultSettings()
        st.verbose = False
        st.tol_gap_abs = tol; st.tol_gap_rel = tol; st.tol_feas = tol
        st.max_iter = 400
        sol = clarabel.DefaultSolver(Pm, q, Am, np.array(b), cones, st).solve()
        x = np.array(sol.x)
        out = {'status': str(sol.status), 'obj_primal': float(sol.obj_val),
               'obj_dual': float(getattr(sol, 'obj_val_dual', np.nan)), 'iters': int(sol.iterations)}
        if x.size == nx:
            g = x[:9]
            G = np.array([[g[0], g[3] + 1j * g[6], g[4] + 1j * g[7]],
                          [g[3] - 1j * g[6], g[1], g[5] + 1j * g[8]],
                          [g[4] - 1j * g[7], g[5] - 1j * g[8], g[2]]])
            out['G_eigs'] = np.linalg.eigvalsh(G).tolist()
            out['s'] = float(x[ns])
        return out


def map_track(C, cd):
    """track generator index -> my generator index (lines by vector, planes by label);
    also checks line incidence labels."""
    mp = {}
    bad = 0
    for g in cd['generators']:
        if g['type'] == 'line':
            v = np.array([complex(*z) for z in g['vector']])
            t = [h for h in range(C.nl) if abs(abs(np.vdot(C.lines[h], v)) - 1) < 1e-7]
            assert len(t) == 1
            inc_tr = sorted(tuple(p) for p in g['incident_rays_(setting,outcome)'])
            inc_me = sorted((int(x), int(o)) for x, o in zip(*np.nonzero(C.orth[t[0]])))
            if inc_tr != inc_me:
                bad += 1
            mp[g['index']] = t[0]
        else:
            x, o = g['ray_(setting,outcome)']
            mp[g['index']] = C.nl + 3 * x + o
    return mp, bad


def worker(args):
    k, nw, mode, infile, outfile = args
    os.environ['OMP_NUM_THREADS'] = '1'
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    from ind_setup import Config
    HERE = os.path.dirname(os.path.abspath(__file__))
    TRACK = os.path.join(HERE, '..', '..', '..', 'fourier', 'landscape')
    C = Config()
    cd = json.load(open(os.path.join(TRACK, 'uniform_bound_certificate_data.json')))
    A = [tuple(w) for w in cd['W_A_words']]
    Bd = Builder(C, A)
    if mode == 'track':
        mp, bad = map_track(C, cd)
        sets = [[mp[g] for g in json.loads(l)['gens']] for l in open(infile)]
    else:
        sets = json.load(open(infile))
    f = open(outfile + '.part%d' % k, 'w')
    for i in range(k, len(sets), nw):
        t = time.time()
        res = Bd.solve(sets[i])
        res['i'] = i
        res['time'] = time.time() - t
        f.write(json.dumps(res) + '\n'); f.flush()
    f.close()
    return k


if __name__ == '__main__':
    import multiprocessing as mpc
    mode, infile, outfile = sys.argv[1], sys.argv[2], sys.argv[3]
    nw = int(sys.argv[4]) if len(sys.argv) > 4 else 2
    ctx = mpc.get_context('spawn')
    with ctx.Pool(nw) as pool:
        pool.map(worker, [(k, nw, mode, infile, outfile) for k in range(nw)])
    rs = []
    for k in range(nw):
        rs += [json.loads(l) for l in open(outfile + '.part%d' % k)]
    rs.sort(key=lambda r: r['i'])
    with open(outfile, 'w') as f:
        for r in rs:
            f.write(json.dumps(r) + '\n')
    print('done', len(rs))
