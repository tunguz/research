"""Support function of W = {G : Tr G = 1, every word excludable at G}, by word
cutting planes (Clarabel directly).  Also returns the single-word dual
matrices H_w (PSD on every plane of word w) of the final SDP: then
L = sum_w H_w + nu I  certifies  max_{G in W} Tr(L G) <= nu  ... (numerically).
Numerical only.
"""
import numpy as np
import scipy.sparse as sp
import clarabel

from oracle import TW, hvec, hmat, Oracle, SETTINGS


def plane_cols(orc, w_word_slots):
    return [orc.Pvec[s] for s in w_word_slots]


def word_slots(geo, w):
    word = geo.words[w]
    return [3 * x + o for x, o in enumerate(word)]


def support(geo, orc, L, S, max_rounds=50, add_per_round=40, tol=1e-8, verbose=False):
    """max Tr(L G) over W (word cutting planes starting from word list S)."""
    S = list(dict.fromkeys(S))
    Lv = hvec(L) * TW
    for rnd in range(max_rounds):
        nW = len(S)
        n = 9 + nW * 28
        rows, b, cones = [], [], []
        # Tr G = 1
        A0 = sp.lil_matrix((1 + 9 * nW, n))
        b0 = np.zeros(1 + 9 * nW)
        A0[0, 0:3] = 1
        b0[0] = 1
        for k, w in enumerate(S):
            sl = word_slots(geo, w)
            for j in range(9):
                A0[1 + 9 * k + j, j] = -1
            for p, s in enumerate(sl):
                o = 9 + 28 * k + 4 * p
                M = orc.Pvec[s]          # 4 x 9
                for j in range(9):
                    for c in range(4):
                        if M[c, j] != 0:
                            A0[1 + 9 * k + j, o + c] = M[c, j]
        rows.append(A0.tocsc())
        b.append(b0)
        cones.append(clarabel.ZeroConeT(1 + 9 * nW))
        As = sp.lil_matrix((4 * 7 * nW, n))
        for k in range(nW):
            for p in range(7):
                o = 9 + 28 * k + 4 * p
                r = 4 * (7 * k + p)
                As[r, o], As[r, o + 1] = -1, -1
                As[r + 1, o], As[r + 1, o + 1] = -1, 1
                As[r + 2, o + 2] = -2
                As[r + 3, o + 3] = -2
        rows.append(As.tocsc())
        b.append(np.zeros(4 * 7 * nW))
        cones += [clarabel.SecondOrderConeT(4)] * (7 * nW)
        A = sp.vstack(rows).tocsc()
        bb = np.concatenate(b)
        q = np.zeros(n)
        q[:9] = -Lv
        P = sp.csc_matrix((n, n))
        sol = clarabel.DefaultSolver(P, q, A, bb, cones, SETTINGS).solve()
        st = str(sol.status)
        if 'Solved' not in st:
            return {'status': st, 'S': S}
        x = np.array(sol.x)
        G = hmat(x[:9])
        val = float(np.real(np.trace(L @ G)))
        # dual multipliers of word equalities -> H_w
        z = np.array(sol.z)
        Hs = {}
        for k, w in enumerate(S):
            zw = z[1 + 9 * k: 1 + 9 * k + 9]
            Hs[w] = hmat(zw / TW)
        # check all words at G
        viol = []
        for w in range(geo.nw):
            m = orc.margin_fixed(geo.elig[w], G)
            if m < -tol:
                viol.append((m, w))
        if verbose:
            print('round %d |S|=%d value %.8f violated %d' % (rnd, nW, val, len(viol)), flush=True)
        if not viol:
            return {'status': 'ok', 'value': val, 'G': G, 'S': S, 'H': Hs, 'nu': float(z[0])}
        viol.sort()
        S += [w for _, w in viol[:add_per_round]]
    return {'status': 'max_rounds', 'value': val, 'G': G, 'S': S}
