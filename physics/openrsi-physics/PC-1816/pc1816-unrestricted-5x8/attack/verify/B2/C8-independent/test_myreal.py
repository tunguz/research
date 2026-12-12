#!/usr/bin/env python3
"""Sanity tests for myreal.py: finite-difference Jacobian check, positive and negative controls, timing."""
import time, json, sys, os
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import myreal as M

rng = np.random.default_rng(1)
for method in ('lm', 'trf'):
    edges = [((0, 0), (1, 0)), ((0, 1), (2, 2)), ((1, 2), (2, 0)), ((0, 2), (1, 1))]
    pb = M.Prob(3, edges, 7.0, method)
    z = pb.start(rng)
    J = pb.jac(z)
    h = 1e-7
    Jn = np.zeros_like(J)
    for k in range(len(z)):
        e = np.zeros_like(z); e[k] = h
        Jn[:, k] = (pb.fun(z + e) - pb.fun(z - e)) / (2 * h)
    print(method, 'max |J - J_fd| =', np.abs(J - Jn).max(), 'shape', J.shape)
    # check plain residual equals vectorized residual
    c, V, g, l = pb.solve(5)
    print(method, 'solve residual2', c, 'plain', M.plain_residual2(3, edges, V, g), 'l', l)

# negative control: the 8-edge README core (A1B1, A1C1, A2C0, A2C1, B0C0, B0C2, B1C1, B1C2): A=0,B=1,C=2
core = [((0,1),(1,1)), ((0,1),(2,1)), ((0,2),(2,0)), ((0,2),(2,1)), ((1,0),(2,0)), ((1,0),(2,2)), ((1,1),(2,1)), ((1,1),(2,2))]
for method in ('lm', 'trf'):
    t0 = time.time(); best = np.inf; nf = 0
    for s in range(16):
        c, V, g, l = M.Prob(3, core, 7.0, method).solve(1000 + s)
        best = min(best, c)
    print(method, 'README core best residual2 over 16 starts', best, f'{time.time()-t0:.2f}s')
# positive control: a single 6-cycle across three settings + matching edges
pos = [((0,0),(1,0)), ((1,0),(2,0)), ((2,0),(0,1)), ((0,1),(1,1)), ((1,1),(2,1)), ((2,1),(0,0))]
for method in ('lm', 'trf'):
    t0 = time.time(); best = np.inf
    for s in range(8):
        c, V, g, l = M.Prob(3, pos, 7.0, method).solve(2000 + s)
        best = min(best, c)
    print(method, 'positive control best residual2', best, f'{time.time()-t0:.2f}s')
