#!/usr/bin/env python3
"""Symbolic + dense numeric check of the lemma algebra in claim F2-2.
(1) Tr(H G) = G33 - G11 + 2 Re(conj(z) G12) for H = [[-1,z,0],[conj z,0,0],[0,0,1]], G Hermitian (sympy);
    and = G33 - G22 + 2 Re(conj(z) G12) for H = [[0,z,0],[conj z,-1,0],[0,0,1]].
(2) For z in {zeta, -1, conj zeta}: min_z 2 Re(conj(z) g) <= -|g| for all g (dense angle grid, plus the
    exact argument: the three angles are 2pi/3 apart, one lies in [2pi/3, 4pi/3] where cos <= -1/2).
(3) Tightness: the bound is attained (equality) at g = |g| e^{i(arg z + pi)}... report max over grid of
    (min_z 2Re(conj z g) + |g|) which must be <= 0 and = 0 at some angles."""
import json, sys
import numpy as np
import sympy as s
g11, g22, g33 = s.symbols('g11 g22 g33', real=True)
x12, y12, x13, y13, x23, y23, zr, zi = s.symbols('x12 y12 x13 y13 x23 y23 zr zi', real=True)
G12, G13, G23 = x12 + s.I*y12, x13 + s.I*y13, x23 + s.I*y23
G = s.Matrix([[g11, G12, G13], [s.conjugate(G12), g22, G23], [s.conjugate(G13), s.conjugate(G23), g33]])
z = zr + s.I*zi
H1 = s.Matrix([[-1, z, 0], [s.conjugate(z), 0, 0], [0, 0, 1]])
H2 = s.Matrix([[0, z, 0], [s.conjugate(z), -1, 0], [0, 0, 1]])
t1 = s.expand((H1*G).trace())
t2 = s.expand((H2*G).trace())
e1 = s.simplify(t1 - (g33 - g11 + 2*s.re(s.conjugate(z)*G12)))
e2 = s.simplify(t2 - (g33 - g22 + 2*s.re(s.conjugate(z)*G12)))
zs = [np.exp(1j*np.pi/3), -1.0, np.exp(-1j*np.pi/3)]
th = np.linspace(0, 2*np.pi, 2000001)
gvals = np.exp(1j*th)
m = np.min(np.stack([2*np.real(np.conj(zz)*gvals) for zz in zs]), axis=0)
res = {'identity_pattern1_residual': str(e1), 'identity_pattern2_residual': str(e2),
       'max_over_angles_of_min_z_2Re(conj z g)+|g|': float(np.max(m + 1)),
       'min_over_angles_of_that': float(np.min(m + 1)),
       'z_cubed': [complex(zz**3).__repr__() for zz in zs]}
print(json.dumps(res, indent=1))
json.dump(res, open(sys.argv[1], 'w'), indent=1)
