"""Resolution test for part (b) of xcheck_clique.py ("729 of 729 words
excludable at G = I").  For the 18 words w of cert_W.json, H_w is traceless and
PSD on the six planes a^perp of w; every line hitting w lies in one of those
planes, so Tr(H_w G) >= 0 on C({w}) and G = I lies on the BOUNDARY of C({w}).
G_eps = I - eps * H_w / ||H_w||_op has Tr(H_w G_eps) < 0, hence G_eps is NOT in
C({w}) (exactly, given the PSD property, which we re-check numerically here).
We ask the same cvxpy+Clarabel model (replica of povm_check.Cone.feasible)
whether G_eps is in C({w}): an 'optimal' answer for G_eps shows the numerical
membership test cannot resolve these boundary words at that eps."""
import json
import os
import sys
import warnings

warnings.filterwarnings('ignore')
TR = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/e57/unresolved'
sys.path.insert(0, TR)
import numpy as np  # noqa: E402
import cvxpy as cp  # noqa: E402
import core  # noqa: E402
import povm_check as PC  # noqa: E402

eng = core.Engine()
cone = PC.Cone(eng.C, None)
NL = cone.nl
widx = {tuple(w): i for i, w in enumerate(eng.C.words)}
s3 = np.sqrt(3)


def Hmat(h):
    h00, h11, h22, x01, y01, x02, y02, x12, y12 = [float(t) for t in h]
    H = np.zeros((3, 3), dtype=complex)
    H[0, 0], H[1, 1], H[2, 2] = h00, h11, h22
    H[0, 1] = x01 + 1j * s3 * y01
    H[0, 2] = x02 + 1j * s3 * y02
    H[1, 2] = x12 + 1j * s3 * y12
    for i, j in ((0, 1), (0, 2), (1, 2)):
        H[j, i] = np.conj(H[i, j])
    return H


def feas(E, G):
    idx = [g for g in range(len(cone.masks)) if (E >> g) & 1]
    Ls = [g for g in idx if g < NL]
    Ps = [g - NL for g in idx if g >= NL]
    c = cp.Variable(len(Ls), nonneg=True) if Ls else None
    Xs = [cp.Variable((2, 2), hermitian=True) for _ in Ps]
    expr = 0
    if Ls:
        expr = expr + sum(c[q] * np.outer(cone.lines[g], cone.lines[g].conj()) for q, g in enumerate(Ls))
    for X, p in zip(Xs, Ps):
        U = cone.planes[p]
        expr = expr + U @ X @ U.conj().T
    prob = cp.Problem(cp.Minimize(0), [expr == G] + [X >> 0 for X in Xs])
    try:
        prob.solve(solver=cp.CLARABEL)
        return prob.status
    except Exception as e:  # noqa: BLE001
        return 'EXC:' + type(e).__name__


def main():
    d = json.load(open(os.path.join(TR, 'cert_W.json')))
    rows = []
    for item in d['tight']:
        w = widx[tuple(item['word'])]
        H = Hmat(item['H'])
        tr = float(np.trace(H).real)
        # PSD on planes of w (planes whose mask contains w)
        pmin = min(float(np.linalg.eigvalsh(cone.planes[p].conj().T @ H @ cone.planes[p])[0])
                   for p in range(len(cone.planes)) if (cone.masks[NL + p] >> w) & 1)
        lmin = min(float(np.vdot(cone.lines[g], H @ cone.lines[g]).real)
                   for g in range(NL) if (cone.masks[g] >> w) & 1)
        E = 0
        for g, m in enumerate(cone.masks):
            if (m >> w) & 1:
                E |= 1 << g
        nrm = np.linalg.norm(H, 2)
        res = {'word': item['word'], 'trH': tr, 'min_plane_eig': pmin, 'min_line_val': lmin,
               'status_at_I': feas(E, np.eye(3))}
        for eps in (1e-2, 1e-3, 1e-4, 1e-5, 1e-6, 1e-7, 1e-8):
            G = np.eye(3) - eps * H / nrm
            res['eps=%g' % eps] = feas(E, G)
            res['TrHG(eps=%g)' % eps] = float(np.trace(H @ G).real)
        rows.append(res)
        print(json.dumps(res), flush=True)
    summ = {}
    for k in rows[0]:
        if k.startswith('eps=') or k == 'status_at_I':
            cnt = {}
            for r in rows:
                cnt[r[k]] = cnt.get(r[k], 0) + 1
            summ[k] = cnt
    print('SUMMARY', json.dumps(summ), flush=True)
    json.dump({'rows': rows, 'summary': summ}, open('boundary_probe.json', 'w'), indent=1)


if __name__ == '__main__':
    main()
