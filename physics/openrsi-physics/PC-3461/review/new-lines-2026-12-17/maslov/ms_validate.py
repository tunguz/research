"""Validation of the Maslov winding code on Lagrangian loops with known index (exact, small examples).

Coordinates (q1, q2, p1, p2) = (t, kappa, V, u_R) with omega = dq1^dp1 + dq2^dp2; a loop of Lagrangian planes
is given by frames (a, b) of 4-vectors; the index is the winding of det(X + iY)^2, X = q-rows, Y = p-rows.
"""
import math
import pathlib
import sys

import numpy as np

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from ms_frames import maslov_winding, omega  # noqa: E402


def loop(fr, N=400):
    return [fr(2*math.pi*k/N) for k in range(N)]


def check(name, frames, expect):
    mu, jmp = maslov_winding(frames)
    lag = max(abs(omega(a, b)) for a, b in frames)
    print('%-62s winding %+.3f (expected %+d), max step %.2f, max |omega(a,b)| %.1e' % (name, mu, expect, jmp, lag))
    return abs(mu - expect) < 1e-6


ok = True
# 1. circle in the (q2, p2) plane times the q1-axis: T = span(d_q1, tangent of the circle); index 2
ok &= check('S^1 x R: circle in (kappa,u) times the t-axis', loop(lambda s: (np.array([1, 0, 0, 0.]),
            np.array([0, -math.sin(s), 0, math.cos(s)]))), 2)
# 2. Clifford torus, loop around the first factor: index 2; around both: 4
ok &= check('Clifford torus, first circle', loop(lambda s: (np.array([-math.sin(s), 0, math.cos(s), 0]),
            np.array([0, 0, 0, 1.]))), 2)
ok &= check('Clifford torus, diagonal (1,1) loop', loop(lambda s: (np.array([-math.sin(s), 0, math.cos(s), 0]),
            np.array([0, -math.sin(s), 0, math.cos(s)]))), 4)
# 3. graph of the differential of S(q) = cos(q1) sin(q2) + q1^2 q2 along a loop in q: index 0
def graph(s):
    q1, q2 = math.cos(s), 2*math.sin(s)
    H = np.array([[-math.cos(q1)*math.sin(q2) + 2*q2, -math.sin(q1)*math.cos(q2) + 2*q1],
                  [-math.sin(q1)*math.cos(q2) + 2*q1, -math.cos(q1)*math.sin(q2)]])
    return (np.array([1, 0, H[0, 0], H[1, 0]]), np.array([0, 1, H[0, 1], H[1, 1]]))
ok &= check('graph of dS over the q-plane (generating function)', loop(graph), 0)
# 4. product of a line field in (t, V) and a figure-eight curve tangent in (kappa, u): index 2*rot = 0
ok &= check('figure-eight in (kappa,u) times a turning line in (t,V)', loop(lambda s: (
    np.array([0, math.cos(s), 0, math.cos(2*s)]), np.array([1, 0, 0.3*math.sin(s), 0]))), 0)
# 5. reduction test: e1 = (0, k_a, V_a, u_a), e2 = (1, k_t, V_t, u_t) with V_a = k_a u_t - u_a k_t (Lagrangian),
#    (k_a, u_a) turning once: index 2 regardless of the t-components
def red(s):
    ka, ua = math.cos(s), math.sin(s)
    kt, ut, Vt = 3*math.sin(2*s) + 1, 2*math.cos(3*s), 5*math.sin(s)
    return (np.array([0, ka, ka*ut - ua*kt, ua]), np.array([1, kt, Vt, ut]))
ok &= check('reduced form: (kappa_a, u_a) turning once, arbitrary t-data', loop(red, 2000), 2)
# 6. the same with strongly anisotropic scales (kappa ~ 1e3, u ~ 1e-3): exact index unchanged, sampling matters
def red_s(s, S=1e3):
    a, b = red(s)
    D = np.diag([1, S, 1, 1/S])
    return (D @ a, D @ b)
print('all exact-index checks passed' if ok else 'VALIDATION FAILURE')
# 6. demonstration, not a check: the same loop after the symplectic rescaling kappa*1e3, u/1e3. The index is
#    still 2, but 400 samples miss the fast half-turns of the phase (step ~ pi). This is why the surface data
#    (kappa up to e^15) are evaluated through the well-scaled reduced curve (log kappa, U_L) instead.
check('DEMO: same, rescaled kappa*1e3, u/1e3, 400 samples (undersampled)', loop(red_s), 2)
check('DEMO: same, rescaled, 200000 samples', loop(red_s, 200000), 2)
