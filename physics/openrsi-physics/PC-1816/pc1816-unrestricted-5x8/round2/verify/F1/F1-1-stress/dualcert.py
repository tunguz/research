#!/usr/bin/env python3
"""Dual (separating) certificates for the recorded 'cone(E) misses W_A' decisions.

For a generator set E, a certificate is (s, Y_w for w in A) with
   Y_w in K(w)^*      i.e.  U_a^dag Y_w U_a >= 0 for every ray a of w,
   Z = s I - sum_w Y_w in cone(E)^*  i.e.  v^dag Z v >= 0 (lines v in E),
                                           U_a^dag Z U_a >= 0 (planes a in E),
   s < 0.
Then any G in W_A with Tr G = 1 and G in cone(E) gives 0 <= <Z,G> = s - sum <Y_w,G> <= s < 0.
The SDP (Clarabel, own model) minimises s with sum_w Tr Y_w = 1.  The returned
point is then REPAIRED and CHECKED in numpy, independent of solver claims:
  eps_w = max(0, -min_a lambda_min(U_a^dag Y_w U_a)),  Y_w' = Y_w + eps_w I,
  delta = max(0, -min over E of the Z-compressions),     Z' = Z + delta I,
  s' = s + sum eps_w + delta   (Z' = s' I - sum Y_w').
s' < 0 certifies the decision (up to float rounding, reported with the scale).
Usage: dualcert.py NOMEET.jsonl OUT.json [start stop]"""
import json, sys, time
import numpy as np
import clarabel
from scipy import sparse
from indep import Conf, LAND

IU = [(0, 1), (0, 2), (1, 2)]


def hv(M):
    v = [M[0, 0].real, M[1, 1].real, M[2, 2].real]
    v += [np.sqrt(2) * M[i, j].real for i, j in IU]
    v += [np.sqrt(2) * M[i, j].imag for i, j in IU]
    return np.array(v)


def vh(v):
    M = np.zeros((3, 3), complex)
    M[0, 0], M[1, 1], M[2, 2] = v[0], v[1], v[2]
    for k, (i, j) in enumerate(IU):
        z = (v[3 + k] + 1j * v[6 + k]) / np.sqrt(2)
        M[i, j] = z; M[j, i] = np.conj(z)
    return M


def comp_map(U):
    """4x9 map: herm-vector of Y -> (m11+m22, m11-m22, 2Re m12, 2Im m12) of U^dag Y U."""
    out = np.zeros((4, 9))
    for k in range(9):
        e = np.zeros(9); e[k] = 1
        M = U.conj().T @ vh(e) @ U
        out[:, k] = [(M[0, 0] + M[1, 1]).real, (M[0, 0] - M[1, 1]).real, 2 * M[0, 1].real, 2 * M[0, 1].imag]
    return out


def line_row(v):
    r = np.zeros(9)
    for k in range(9):
        e = np.zeros(9); e[k] = 1
        r[k] = (v.conj() @ vh(e) @ v).real
    return r


class Dual:
    def __init__(self, C, Awords):
        self.C = C
        self.A = Awords
        self.nA = len(Awords)
        self.CM = [comp_map(U) for U in C.U]
        self.LR = [line_row(v) for v in C.lines]
        eI = hv(np.eye(3))
        # static part: variables x = [s, u(9), y(9 nA)]
        nA = self.nA
        self.nx = 1 + 9 + 9 * nA
        rows = []
        # zero cone: u - sum y = 0 (9), u0+u1+u2 = 1 (1)
        Z0 = sparse.lil_matrix((10, self.nx))
        for k in range(9):
            Z0[k, 1 + k] = 1.0
            for w in range(nA):
                Z0[k, 10 + 9 * w + k] = -1.0
        Z0[9, 1] = Z0[9, 2] = Z0[9, 3] = 1.0
        self.Z0 = Z0.tocsr(); self.b0 = np.zeros(10); self.b0[9] = 1.0
        # SOC blocks for Y_w in K(w)^*:  s_cone = -A x  => A = -comp_map on y_w block
        blocks = []
        for w, word in enumerate(Awords):
            for x, o in enumerate(word):
                Bk = sparse.lil_matrix((4, self.nx))
                M = self.CM[3 * x + o]
                for r in range(4):
                    for k in range(9):
                        if M[r, k] != 0:
                            Bk[r, 10 + 9 * w + k] = -M[r, k]
                blocks.append(Bk.tocsr())
        self.Ybl = sparse.vstack(blocks).tocsr()
        self.nYsoc = len(blocks)
        self.eI = eI

    def solve(self, E):
        """E: list of my generator indices.  Returns dict."""
        C = self.C
        Ls = [g for g in E if g < C.nl]
        Ps = [g - C.nl for g in E if g >= C.nl]
        nx = self.nx
        # Z = s I - U(u)  (u = sum y) ; herm-vec(Z) = s eI - u
        rowsN = []
        for g in Ls:
            r = np.zeros(nx)
            r[0] = -(self.LR[g] @ self.eI)       # v^dag Z v = s |v|^2 - LR.u >= 0  ->  -(..) <= 0
            r[1:10] = self.LR[g]
            rowsN.append(r)
        rowsP = []
        for p in Ps:
            M = self.CM[p]
            Bk = np.zeros((4, nx))
            Bk[:, 0] = -(M @ self.eI)
            Bk[:, 1:10] = M
            rowsP.append(Bk)
        Alist = [self.Z0]
        blist = [self.b0]
        cones = [clarabel.ZeroConeT(10)]
        if rowsN:
            Alist.append(sparse.csr_matrix(np.array(rowsN))); blist.append(np.zeros(len(rowsN)))
            cones.append(clarabel.NonnegativeConeT(len(rowsN)))
        Alist.append(self.Ybl); blist.append(np.zeros(4 * self.nYsoc))
        cones += [clarabel.SecondOrderConeT(4)] * self.nYsoc
        for Bk in rowsP:
            Alist.append(sparse.csr_matrix(Bk)); blist.append(np.zeros(4))
            cones.append(clarabel.SecondOrderConeT(4))
        A = sparse.vstack(Alist).tocsc()
        b = np.concatenate(blist)
        q = np.zeros(nx); q[0] = 1.0
        st = clarabel.DefaultSettings(); st.verbose = False
        st.tol_gap_abs = 1e-10; st.tol_gap_rel = 1e-10; st.tol_feas = 1e-10; st.max_iter = 300
        sol = clarabel.DefaultSolver(sparse.csc_matrix((nx, nx)), q, A, b, cones, st).solve()
        status = str(sol.status)
        x = np.array(sol.x)
        return status, x, self.check(E, x)

    def check(self, E, x):
        """Repair and verify a candidate certificate in numpy (independent of the solver)."""
        C = self.C
        s = float(x[0])
        Ys = [vh(x[10 + 9 * w: 19 + 9 * w]) for w in range(self.nA)]
        eps_tot = 0.0
        ymax = 0.0
        for w, word in enumerate(self.A):
            lam = min(np.linalg.eigvalsh(C.U[3 * x_ + o].conj().T @ Ys[w] @ C.U[3 * x_ + o])[0] for x_, o in enumerate(word))
            eps_tot += max(0.0, -lam)
            ymax = max(ymax, np.abs(Ys[w]).max())
        Z = s * np.eye(3) - sum(Ys)
        vals = []
        for g in E:
            if g < C.nl:
                v = C.lines[g]
                vals.append((v.conj() @ Z @ v).real)
            else:
                U = C.U[g - C.nl]
                vals.append(np.linalg.eigvalsh(U.conj().T @ Z @ U)[0])
        delta = max(0.0, -min(vals)) if vals else 0.0
        s2 = s + eps_tot + delta
        return {'s': s, 'eps_tot': eps_tot, 'delta': delta, 's_repaired': s2, 'ymax': ymax}


def main():
    nm = sys.argv[1]; out = sys.argv[2]
    lo = int(sys.argv[3]) if len(sys.argv) > 3 else 0
    hi = int(sys.argv[4]) if len(sys.argv) > 4 else 10 ** 9
    C = Conf()
    mp, d = C.map_track_generators()
    Awords = [tuple(w) for w in d['W_A_words']]
    Afile = json.load(open(LAND + '/w_map.jsonl.active.json'))
    assert sorted(C.widx[w] for w in Awords) == sorted(Afile), 'W_A word lists differ'
    D = Dual(C, Awords)
    recs = [json.loads(l) for l in open(nm)]
    t0 = time.time()
    res = []
    fo = open(out + '.jsonl', 'w')
    for i, r in enumerate(recs[lo:hi], start=lo):
        E = sorted(mp[g] for g in r['gens'])
        st, x, chk = D.solve(E)
        rec = {'i': i, 'n_gens': len(E), 'status': st, **chk, 'certified': bool(chk['s_repaired'] < -1e-9)}
        res.append(rec)
        fo.write(json.dumps(rec) + '\n'); fo.flush()
        if i % 100 == 0:
            print(i, round(time.time() - t0, 1), rec, flush=True)
    ok = [r for r in res if r['certified']]
    summ = {'file': nm, 'range': [lo, min(hi, len(recs))], 'n': len(res), 'n_certified': len(ok),
            'not_certified': [r for r in res if not r['certified']],
            'max_s_repaired': max(r['s_repaired'] for r in res) if res else None,
            'max_ymax': max(r['ymax'] for r in res) if res else None,
            'max_eps_tot': max(r['eps_tot'] for r in res) if res else None,
            'max_delta': max(r['delta'] for r in res) if res else None,
            'time': round(time.time() - t0, 1)}
    json.dump(summ, open(out, 'w'), indent=1)
    print(json.dumps({k: v for k, v in summ.items() if k != 'not_certified'}), 'n_not_cert', len(summ['not_certified']), flush=True)


if __name__ == '__main__':
    main()
