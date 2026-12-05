"""Quad-precision helpers for the separatrix layer of the Henon-Heiles return map."""
import sys
from pathlib import Path
HERE = Path(__file__).resolve().parent
SEARCH = HERE.parent / 'hh30-search'
sys.path.insert(0, str(HERE)); sys.path.insert(0, str(SEARCH / 'search'))
import sys
import numpy as np
from qmap import QMap, mp, eig, vv, cross, coordinates, fl

Rv = vv(1, -1)                      # reversor R(y, py) = (y, -py)

class Layer:
    def __init__(self, E):
        self.E = str(E); self.P = QMap(self.E)
        guessU = {'0.04': (0.1047, 0.2192)}.get(self.E, (0.1201, 0.2311))
        self.U = self.P.fixed(guessU)
        _, J = self.P(self.U, True)
        self.lam, self.u, self.s = eig(J)
        self.mu = mp.log(self.lam)
        self.L = self.U * Rv

    def H(self, z, n, jac=False):
        """n half-returns (n = 2 is one application of P)."""
        self.P.mem.clear()
        return self.P(z, jac, halves=n)

    def Wu(self, tau, branch, n, s0=mp.mpf('1e-9'), jac=False):
        """Point of W^u(U) at phase tau (tau+1 is one more return), after n returns from the linear seed."""
        s = branch * s0 * self.lam ** mp.mpf(tau)
        z0 = self.U + s * self.u
        if not jac:
            return self.H(z0, 2 * n)
        z, A = self.H(z0, 2 * n, True)
        return z, (A @ self.u) * s * self.mu        # dz/dtau

def secant(f, a, b, tol=mp.mpf('1e-30'), maxit=60):
    fa, fb = f(a), f(b)
    for _ in range(maxit):
        if fb == fa: break
        c = b - fb * (b - a) / (fb - fa)
        a, fa, b = b, fb, c
        fb = f(b)
        if abs(b - a) < tol * max(1, abs(b)): break
    return b
