"""Frames of the solution surface in R^4 = (t, kappa, V, u_R) from ms_surface.py output. Floating point.

Conventions (left slope normalized to 1):  t = log K,  kappa = k_R/k_L = exp(out[16]),  ell = out[17]
(full length), V = 2 ell/3,  U = log(G^2 P),  U_L = 2 log g + log p,  U_R = 2 log g_R + log p_R,
u_i = U_i - 2t/3.  First variation on the surface:  du_L + kappa du_R = V dt.
"""
import math
import numpy as np


def F_of(out, A, t):
    """(t, kappa, V, u_R, u_L) from a shot output, its axis data A and t = log K"""
    kap = math.exp(out[16])
    V = 2.0*out[17]/3.0
    UR = 2*math.log(out[6]) + math.log(out[7]) if out[6] > 0 and out[7] > 0 else float('nan')
    UL = 2*A[0] + A[1]
    return np.array([t, kap, V, UR - 2*t/3, UL - 2*t/3])


def frames(z):
    """per crossing: F (5), tangent e1 (fixed K) and e2 (dt = 1), both as 5-vectors (t, kappa, V, u_R, u_L),
    gradient of It, residuals of the first variation on e1, e2, and the Lagrangian residual."""
    K = float(z['K']); t0 = math.log(K); n = int(z['n'])
    N = len(z['th'])
    Fs = np.zeros((N, 5)); E1 = np.zeros((N, 5)); E2 = np.zeros((N, 5)); G = np.zeros((N, 3))
    for j in range(N):
        th = z['th'][j]; A = z['A'][j]
        Fs[j] = F_of(z['out'][j], A, t0)
        vecs = [np.array([math.cos(th), math.sin(th), 0.0]), np.array([-math.sin(th), math.cos(th), 0.0]),
                np.array([0.0, 0.0, 1.0])]
        dF = np.zeros((3, 5)); dI = np.zeros(3)
        for k in range(3):
            h = z['h'][j, k]; v = vecs[k]
            Fp = F_of(z['op'][j, k], A + h*v[:2], t0 + h*v[2])
            Fm = F_of(z['om'][j, k], A - h*v[:2], t0 - h*v[2])
            dF[k] = (Fp - Fm)/(2*h)
            dI[k] = (z['op'][j, k, 3] - z['om'][j, k, 3])/(2*h)
        G[j] = dI
        g1, g2, g3 = dI
        w1 = np.array([-g2, g1, 0.0])/math.hypot(g1, g2)
        w2 = np.array([-g3*g1/(g1*g1 + g2*g2), -g3*g2/(g1*g1 + g2*g2), 1.0])
        E1[j] = w1 @ dF
        E2[j] = w2 @ dF
    return Fs, E1, E2, G


def first_variation_residuals(Fs, E1, E2):
    kap, V = Fs[:, 1], Fs[:, 2]
    r1 = (E1[:, 4] + kap*E1[:, 3] - V*E1[:, 0])/(np.abs(E1[:, 4]) + kap*np.abs(E1[:, 3]) + 1e-300)
    r2 = (E2[:, 4] + kap*E2[:, 3] - V*E2[:, 0])/V
    return r1, r2


def omega(a, b):
    """omega = dt^dV + dkappa^du_R on 4-vectors (t, kappa, V, u_R)"""
    return (a[..., 0]*b[..., 2] - a[..., 2]*b[..., 0]) + (a[..., 1]*b[..., 3] - a[..., 3]*b[..., 1])


def lagrangian_residual(E1, E2):
    a, b = E1[:, :4], E2[:, :4]
    w = omega(a, b)
    # scale: the two products that cancel
    s = np.abs(a[:, 0]*b[:, 2]) + np.abs(a[:, 2]*b[:, 0]) + np.abs(a[:, 1]*b[:, 3]) + np.abs(a[:, 3]*b[:, 1])
    return w/s


def psi(F, e):
    """reversal: image of the point F = (t, kappa, V, u_R, u_L) and of a tangent vector e (5-vector)"""
    t, k, V, uR, uL = F
    Fi = np.array([t, 1/k, V/k, uL, uR])
    dt, dk, dV, duR, duL = e
    ei = np.array([dt, -dk/k**2, dV/k - V*dk/k**2, duL, duR])
    return Fi, ei


def to_log(F, e):
    """coordinates (t, log kappa, V, w = kappa u_R): symplectic for dt^dV + dkappa^du_R"""
    t, k, V, uR = F[:4]
    dt, dk, dV, duR = e[:4]
    return np.array([dt, dk/k, dV, uR*dk + k*duR])


def maslov_winding(frames4):
    """frames4: list of (e1, e2) 4-vectors (t, kappa, V, u) in order around a loop; winding of det(X+iY)^2"""
    ph = []
    for a, b in frames4:
        X = np.array([[a[0], b[0]], [a[1], b[1]]])
        Y = np.array([[a[2], b[2]], [a[3], b[3]]])
        d = np.linalg.det(X + 1j*Y)
        ph.append(2*np.angle(d))
    ph = np.array(ph)
    dph = np.diff(np.append(ph, ph[0]))
    dph = (dph + np.pi) % (2*np.pi) - np.pi
    return dph.sum()/(2*np.pi), np.abs(dph).max()


def rotation(x, y):
    dx = np.diff(np.append(x, x[0])); dy = np.diff(np.append(y, y[0]))
    a = np.arctan2(dy, dx)
    da = np.diff(np.append(a, a[0]))
    da = (da + np.pi) % (2*np.pi) - np.pi
    return da.sum()/(2*np.pi), np.abs(da).max()
