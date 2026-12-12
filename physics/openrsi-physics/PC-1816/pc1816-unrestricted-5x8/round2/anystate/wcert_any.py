#!/usr/bin/env python3
"""Step 2 of track N: exact W-emptiness certificates.

For each configuration classified W = empty (results/classify.jsonl), solve
  maximize eps  s.t.  U_x^dag H_w U_x - eps I >= 0  for every word w in S and
                      every ray of w  (orthonormal plane bases U_x),
                      sum_w H_w = -I,  |entries of H_w| <= 100,
over a word set S (the dual support of the infeasible W-SOCP, then all
words if needed), round every H_w to Q(omega) / Q(i) with a small common
denominator, and verify exactly with verify_wempty.check_entry (standard
library, Fractions).  Output: results/wcerts.json (only exactly verified
certificates) and results/wcert_log.jsonl.
Usage: wcert_any.py [--procs 4] [--libs e57,real2,gauss2]
"""
import argparse
import json
import os
import sys
import time
from fractions import Fraction

for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[v] = '1'

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

SQ3 = 3 ** 0.5


def cert_socp(geo, widx, bound=100.0):
    import numpy as np
    import scipy.sparse as sp
    import clarabel
    import core
    m = geo.m
    n = len(widx)
    nvar = 9 * n + 1
    ie = 9 * n
    rows, cols, vals, b = [], [], [], []
    cones = []
    r = 0
    # sum_w h_w = -vec(I)
    for i in range(9):
        for q in range(n):
            rows.append(r + i); cols.append(9 * q + i); vals.append(1.0)
    b.extend([-1.0, -1.0, -1.0, 0, 0, 0, 0, 0, 0])
    r += 9
    cones.append(clarabel.ZeroConeT(9))
    # precompute compression maps per slot: 4x9 (p+s, p-s, 2Re z, 2Im z)
    lin = {}
    E = np.eye(9)
    for key, U in geo.U.items():
        L = np.zeros((4, 9))
        for k in range(9):
            Hk = core.hmat(E[k])
            p = (U[:, 0].conj() @ Hk @ U[:, 0]).real
            s_ = (U[:, 1].conj() @ Hk @ U[:, 1]).real
            z = U[:, 0].conj() @ Hk @ U[:, 1]
            L[:, k] = [p + s_, p - s_, 2 * z.real, 2 * z.imag]
        lin[key] = L
    for q, wi in enumerate(widx):
        w = geo.words[wi]
        for x in range(m):
            L = lin[(x, w[x])]
            for i in range(4):
                for k in range(9):
                    if abs(L[i, k]) > 0:
                        rows.append(r + i); cols.append(9 * q + k); vals.append(-L[i, k])
            rows.append(r); cols.append(ie); vals.append(2.0)
            b.extend([0.0] * 4)
            r += 4
            cones.append(clarabel.SecondOrderConeT(4))
    # box bounds and eps <= 1
    nb_rows = 0
    for k in range(9 * n):
        rows.append(r + nb_rows); cols.append(k); vals.append(1.0); b.append(bound); nb_rows += 1
        rows.append(r + nb_rows); cols.append(k); vals.append(-1.0); b.append(bound); nb_rows += 1
    rows.append(r + nb_rows); cols.append(ie); vals.append(1.0); b.append(1.0); nb_rows += 1
    r += nb_rows
    cones.append(clarabel.NonnegativeConeT(nb_rows))
    A = sp.csc_matrix((vals, (rows, cols)), shape=(r, nvar))
    qv = np.zeros(nvar)
    qv[ie] = -1.0
    st = clarabel.DefaultSettings()
    st.verbose = False
    st.max_iter = 300
    solver = clarabel.DefaultSolver(sp.csc_matrix((nvar, nvar)), qv, A, np.array(b), cones, st)
    sol = solver.solve()
    status = str(sol.status).split('.')[-1]
    if status not in ('Solved', 'AlmostSolved'):
        return status, None, None
    x = np.array(sol.x)
    return status, float(x[ie]), [core.hmat(x[9 * q:9 * q + 9]) for q in range(n)]


def to_field(z, eis, den):
    if eis:
        q = 2 * z.imag / SQ3
        p = z.real + q / 2
    else:
        p, q = z.real, z.imag
    return (Fraction(round(p * den), den), Fraction(round(q * den), den))


def round_cert(Hs, eis, den):
    out = []
    for H in Hs:
        H = (H + H.conj().T) / 2
        M = [[None] * 3 for _ in range(3)]
        for i in range(3):
            M[i][i] = (Fraction(round(H[i, i].real * den), den), Fraction(0))
            for j in range(i + 1, 3):
                p, q = to_field(H[i, j], eis, den)
                M[i][j] = (p, q)
                # conjugate
                if eis:
                    M[j][i] = (p - q, -q)
                else:
                    M[j][i] = (p, -q)
        out.append([[[str(a), str(c)] for a, c in row] for row in M])
    return out


def job(arg):
    for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS'):
        os.environ[v] = '1'
    import numpy as np
    import core
    import verify_wempty as VW
    lib, idx = arg['lib'], arg['idx']
    t0 = time.time()
    rec = {'lib': lib, 'idx': idx, 'm': len(idx)}
    eis = (lib == 'e57')
    try:
        geo = core.Geo(core.alice_from(lib, idx))
        sup = arg.get('dual_support') or []
        tries = []
        if sup:
            tries.append(sup[:60])
            tries.append(sup[:200])
        tries = [(S, 100.0) for S in tries]
        tries += [(list(range(geo.nw)), B) for B in (100.0, 1000.0, 10000.0)]
        for S, Bd in tries:
            status, eps, Hs = cert_socp(geo, S, bound=Bd)
            rec.setdefault('attempts', []).append([len(S), Bd, status, eps])
            if Hs is None or eps is None or eps <= 1e-9:
                continue
            # drop words with negligible H (keeps sum = -I up to rounding)
            for den in (10 ** 3, 10 ** 4, 10 ** 6, 10 ** 8, 10 ** 10):
                H_r = round_cert(Hs, eis, den)
                c = {'lib': lib, 'idx': list(idx), 'field': VW.FIELD_NAME[lib],
                     'words': [list(geo.words[wi]) for wi in S], 'H': H_r}
                try:
                    VW.check_entry(c)
                except AssertionError:
                    continue
                # prune words whose rounded H is zero
                keep = [k for k, H in enumerate(H_r) if any(Fraction(a) != 0 or Fraction(b) != 0 for row in H for a, b in row)]
                if len(keep) < len(H_r):
                    c2 = dict(c, words=[c['words'][k] for k in keep], H=[c['H'][k] for k in keep])
                    try:
                        VW.check_entry(c2)
                        c = c2
                    except AssertionError:
                        pass
                rec['ok'] = True
                rec['eps'] = eps
                rec['den'] = den
                rec['nwords'] = len(c['words'])
                rec['cert'] = c
                rec['time'] = round(time.time() - t0, 3)
                return rec
        rec['ok'] = False
    except Exception as e:
        import traceback
        rec['ok'] = False
        rec['err'] = repr(e) + traceback.format_exc()[-600:]
    rec['time'] = round(time.time() - t0, 3)
    return rec


def selfcheck_library(libs=('e57', 'gauss2', 'real2', 'u12')):
    """Exact library reconstruction == float library of search/library_sweep (as rays, same order)."""
    import numpy as np
    import core
    import verify_wempty as VW
    w = np.exp(2j * np.pi / 3)
    z = np.exp(1j * np.pi / 6)

    def num(e):
        if isinstance(e, VW.Z12):
            return sum(float(c) * z ** k for k, c in enumerate(e.c))
        return float(e.p) + float(e.q) * (w if e.eis else 1j)
    for lib in libs:
        R, B = core.library(lib)
        Re, Be = VW.library(lib)
        assert len(R) == len(Re) and B == Be, lib
        for a, e in zip(R, Re):
            v = np.array([num(x) for x in e])
            v = v / np.linalg.norm(v)
            assert abs(abs(np.vdot(a, v)) - 1) < 1e-12, lib
        print('library', lib, 'rays', len(R), 'bases', len(B), 'exact == float: OK', flush=True)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--procs', type=int, default=4)
    ap.add_argument('--libs', default='e57,real2,gauss2')
    ap.add_argument('--inp', default=os.path.join(HERE, 'results', 'classify.jsonl'))
    ap.add_argument('--out', default=os.path.join(HERE, 'results', 'wcert_log.jsonl'))
    ap.add_argument('--limit', type=int, default=0)
    args = ap.parse_args()
    selfcheck_library(tuple(args.libs.split(',')))
    libs = set(args.libs.split(','))
    recs = [json.loads(l) for l in open(args.inp) if l.strip()]
    todo = [r for r in recs if r.get('W') == 'empty' and r['lib'] in libs]
    # priority: E57 six-basis, then five-basis, then the rest
    prio = {'e57_six': 0, 'near5': 1, 'five_untested': 2}
    todo.sort(key=lambda r: (prio.get(r['source'], 5), r['m']))
    done = set()
    if os.path.exists(args.out):
        for l in open(args.out):
            try:
                r = json.loads(l)
                if r.get('ok'):
                    done.add((r['lib'], tuple(r['idx'])))
            except Exception:
                pass
    todo = [r for r in todo if (r['lib'], tuple(r['idx'])) not in done]
    if args.limit:
        todo = todo[:args.limit]
    print('todo', len(todo), 'already certified', len(done), flush=True)
    import multiprocessing as mp
    ctx = mp.get_context('spawn')
    t0 = time.time()
    n = nok = 0
    with open(args.out, 'a') as f, ctx.Pool(args.procs) as P:
        for rec in P.imap_unordered(job, todo, chunksize=2):
            f.write(json.dumps(rec) + '\n')
            f.flush()
            n += 1
            nok += bool(rec.get('ok'))
            if n % 100 == 0:
                print(n, 'ok', nok, '%.0fs' % (time.time() - t0), flush=True)
    print('finished', n, 'ok', nok, '%.0fs' % (time.time() - t0), flush=True)


if __name__ == '__main__':
    main()
