#!/usr/bin/env python3
"""C5 independent check, part 2 (NUMERICAL): residuals and Jacobian of region_real.Problem.

My own residual implementation (explicit loops, my own state map from the factored closed forms
proved in region_exact.py) is compared row by row with
  * region_real.Problem.fun   (object under test), both modes, with Bob line vectors and
    line-line pairs (the track's selftest did not exercise line_line);
  * nonmax/real3.Problem.fun  (archived reference) at the same G (states inside real3's box).
The analytic region_real.Problem.jac is compared with a Richardson-extrapolated central
difference of MY residual (so it is checked against the derivative of the correct function),
at random points and at parameter-boundary points (u=0, u=1, v=0, v=1, large b in open mode).
"""
import json
import os
import sys

for k in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[k] = '1'
import numpy as np  # noqa: E402

ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
sys.path.insert(0, os.path.join(ROOT, 'attack/state/cores'))
sys.path.insert(0, os.path.join(ROOT, 'nonmax'))
import region_real as RR  # noqa: E402  (object under test)
import real3  # noqa: E402  (archived reference)


def my_state(a, b, m, mode):
    h = 1.0 / (2 * m)
    uu = np.sin(a) ** 2
    vv = np.sin(b) ** 2 if mode == 'closed' else np.exp(-b * b)
    s2 = 1.0 - (1 - vv) * (0.5 * (1 - uu) + uu * h)
    s3 = h + (1 - uu) * ((1 + vv) / 2 - h)
    return np.array([1.0, s2 * s2, s3 * s3])


def my_residual(z, P, edges, m, mode, nl=0, line_alice=(), line_line=()):
    nv = 3 * P + nl
    V = z[:3 * nv] + 1j * z[3 * nv:6 * nv]
    V = V.reshape(nv, 3)
    g = my_state(z[6 * nv], z[6 * nv + 1], m, mode)
    L = np.sqrt(g)
    r = []

    def push(val, real_only):
        r.append(val.real)
        if not real_only:
            r.append(val.imag)
    for x in range(P):
        for i in range(3):
            for j in range(i, 3):
                push(np.sum(np.conj(V[3 * x + i]) * V[3 * x + j]) - (1.0 if i == j else 0.0), i == j)
    for (x, i), (y, j) in edges:
        A, B = 3 * x + i, 3 * y + j
        push(np.sum(np.conj(V[A]) * g * V[B]), A == B)
    for (x, i), l in line_alice:
        push(np.sum(np.conj(V[3 * x + i]) * L * V[3 * P + l]), False)
    for l1, l2 in line_line:
        push(np.sum(np.conj(V[3 * P + l1]) * V[3 * P + l2]), l1 == l2)
    for l in range(nl):
        push(np.sum(np.abs(V[3 * P + l]) ** 2) - 1.0, True)
    return np.array(r)


def richardson_jac(f, z, h0=1e-3):
    """Central differences at h0 and h0/2, Richardson-combined (O(h^4))."""
    f0 = f(z)
    J = np.zeros((len(f0), len(z)))
    for k in range(len(z)):
        e = np.zeros_like(z)
        e[k] = 1.0
        d1 = (f(z + h0 * e) - f(z - h0 * e)) / (2 * h0)
        d2 = (f(z + h0 / 2 * e) - f(z - h0 / 2 * e)) / h0
        J[:, k] = (4 * d2 - d1) / 3
    return J


def main():
    rng = np.random.default_rng(20261206)
    st = json.load(open(os.path.join(ROOT, 'nonmax/results/cegar_B8_state.json')))
    st4 = json.load(open(os.path.join(ROOT, 'nonmax/results/cegar_P4B11_state.json')))
    cases = []
    for ci in (0, 17, 136):
        cases.append(('B8core%d' % ci, 5, [tuple(map(tuple, e)) for e in st['cores'][ci]], 13))
    for ci in (0, 27):
        cases.append(('P4B11core%d' % ci, 4, [tuple(map(tuple, e)) for e in st4['cores'][ci]], 15))
    report = {'fun_vs_mine': [], 'fun_vs_real3': [], 'jac_vs_fd_of_mine': []}
    for name, P, E, m in cases:
        for mode in ('closed', 'open'):
            for with_lines in (False, True):
                extra = {}
                nl = 0
                la, ll = (), ()
                if with_lines:
                    nl = 2
                    la = [((0, 1), 0), ((1, 2), 0), ((2, 0), 1)]
                    ll = [(0, 1)]
                    extra = dict(lines=[0, 1], line_alice=la, line_line=ll)
                pb = RR.Problem(P, E, m, mode, **extra)
                for trial in range(4):
                    z = pb.start(rng)
                    if trial == 1:     # u = 1 (2m edge), v at an edge
                        z[-2] = np.pi / 2
                        z[-1] = 0.0 if mode == 'closed' else 0.0
                    if trial == 2:     # u = 0, v = 1 (closed) / large b (open)
                        z[-2] = 0.0
                        z[-1] = np.pi / 2 if mode == 'closed' else 4.0
                    f_rr = pb.fun(z)[:pb.mcore]
                    f_me = my_residual(z, P, E, m, mode, nl, la, ll)
                    assert len(f_me) == pb.mcore, (len(f_me), pb.mcore)
                    d = float(np.max(np.abs(f_rr - f_me)))
                    report['fun_vs_mine'].append(d)
                    # padding rows zero, regularizer row as documented
                    rest = pb.fun(z)[pb.mcore:]
                    if mode == 'open':
                        assert abs(rest[0] - RR.REG * z[-1]) < 1e-30
                        rest = rest[1:]
                    assert np.all(rest == 0)
                    # cost excludes regularizer
                    assert abs(pb.cost(z) - float(np.sum(f_me ** 2))) <= 1e-12 * max(1, float(np.sum(f_me ** 2)))
                    # Jacobian: analytic (region_real) vs Richardson FD of MY residual
                    Jrr = pb.jac(z)[:pb.mcore]
                    Jfd = richardson_jac(lambda zz: my_residual(zz, P, E, m, mode, nl, la, ll), z)
                    dj = float(np.max(np.abs(Jrr - Jfd)))
                    report['jac_vs_fd_of_mine'].append(dj)
                    if mode == 'open':
                        Jfull = pb.jac(z)
                        assert Jfull[pb.mcore, -1] == RR.REG and np.count_nonzero(Jfull[pb.mcore]) == 1
                    # real3 comparison at the same G (only if inside real3's box |log g| <= SMAX)
                    g = my_state(z[-2], z[-1], m, mode)
                    lg = np.log(g[1:])
                    if np.all(np.abs(lg) < real3.SMAX * 0.999):
                        p3 = real3.Problem(P, E, **extra)
                        z3 = z.copy()
                        z3[-2:] = np.arctanh(lg / real3.SMAX)
                        f3 = p3.fun(z3)[:p3.m]
                        report['fun_vs_real3'].append(float(np.max(np.abs(f3 - f_me))))
                print(f'{name} {mode} lines={with_lines}: max|fun-mine| {max(report["fun_vs_mine"][-4:]):.2e} '
                      f'max|J-FD(mine)| {max(report["jac_vs_fd_of_mine"][-4:]):.2e}', flush=True)
    summ = {k: (max(v) if v else None) for k, v in report.items()}
    summ['n_points'] = {k: len(v) for k, v in report.items()}
    print(json.dumps(summ, indent=1))
    json.dump({'summary': summ, 'all': report}, open(sys.argv[1], 'w'), indent=1)


if __name__ == '__main__':
    main()
