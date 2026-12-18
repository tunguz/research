"""Order tops, part 5: an independent second-order computation on the reflection-fixed line of an odd seed, in the
volume coordinate x of BRANCH_TOPOLOGY.md (exact rationals, sympy), and the odd peak it predicts.

Expansion along t = 0 with amplitude eps = W(-1) (W = G'''/G on [-1,1]):
  G = m + eps g1 + eps^2 g2,  Q = b A + eps q1 + eps^2 q2,  W = eps w0 + eps^2 v,   w0 = P_l'''/P_l'''(-1),
  g1 = z + a P_l (BRANCH_TOPOLOGY (9)), z from the projected first mode equation (10);
  b {A v'' - 8 x v' + n(n+7) v} = -D(g1,q1) w0,  v odd, v(-1) = 0 (so that eps = W(-1) exactly);
  g2''' = g1 w0 + m v, g2 even, g2''(0) = -(b v'(0) + q1(0) w0'(0))/10, constant z2 from
  int A^3 w0 [D(g1,q1) v + D(g2,q2) w0] = 0;  q_j = Dirichlet(6 g_j);
  K from the axis identity K = 2 g P [r^2 G''(-1) + 2(1-g)(P-g)].
Output: K_eps, K_epseps, Gamma(eps) = log(K/K_n)/b^2 to second order, the quadratic peak
  M^(2) = K_n exp(b^2 Gamma_1^2/(4|Gamma_2|)), and its error against PROJECT/odd_maxima.csv.
This does not use the phase-coordinate recursion of odd_maximum.py.  FLOATING POINT only in the final comparison.
Run: python3 tops_oddquad.py ODD_MAXIMA_CSV n1 n2 ... > tops_oddquad.txt
"""
import sys

import mpmath as mp
import sympy as sp

import tops_seed as S

x = S.x
A = S.A
mp.mp.dps = 40


def odd_line(n):
    l, lam, b, m = S.seed_constants(n)
    P = sp.legendre(l, x)
    p3 = sp.expand(P.diff(x, 3))
    a = m/p3.subs(x, -1)
    w0 = sp.expand(p3/p3.subs(x, -1))
    z = sp.Symbol('z')
    g1 = z + a*P
    q1 = S.dirichlet(6*g1)
    proj1 = S.integral(A**3*w0*S.mode_change(g1, q1, w0))
    zval, = sp.solve(proj1, z)
    g1 = sp.expand(g1.subs(z, zval))
    q1 = sp.expand(q1.subs(z, zval))
    # second-order mode correction: b{A v'' - 8 x v' + n(n+7) v} = -D(g1,q1) w0, odd polynomial
    residual = sp.expand(-S.mode_change(g1, q1, w0)/b)
    v = sp.S.Zero
    deg = sp.degree(residual, x)
    for j in range(deg, 0, -2):
        cj = residual.coeff(x, j)
        diag = n*(n + 7) - j*(j + 7)
        if diag == 0:
            assert cj == 0, ("solvability at the kernel degree", n, cj)
            continue
        term = (cj/diag)*x**j
        v += term
        residual = sp.expand(residual - (A*term.diff(x, 2) - 8*x*term.diff(x) + n*(n + 7)*term))
    assert residual == 0
    v = sp.expand(v - v.subs(x, -1)*w0)
    acc = -(b*v.diff(x).subs(x, 0) + q1.subs(x, 0)*w0.diff(x).subs(x, 0))/10
    z2 = sp.Symbol('z2')
    g2 = z2 + acc*x**2/2 + S.primitive(S.primitive(S.primitive(sp.expand(g1*w0 + m*v))))
    q2 = S.dirichlet(6*g2)
    # check the second-order first equation everywhere: b A v' + q1 w0' + 3(b A' v + q1' w0) + 10 g2'' = 0
    chk = sp.expand(b*A*v.diff(x) + q1*w0.diff(x) + 3*(b*A.diff(x)*v + q1.diff(x)*w0) + 10*g2.diff(x, 2))
    assert chk == 0, "second-order flux identity"
    proj2 = S.integral(A**3*w0*(S.mode_change(g1, q1, v) + S.mode_change(g2, q2, w0)))
    z2val, = sp.solve(proj2, z2)
    g2 = sp.expand(g2.subs(z2, z2val))
    q2 = sp.expand(q2.subs(z2, z2val))
    e = sp.Symbol('e')
    K, g, Pax = S.axis_K(m + e*g1 + e**2*g2, b*A + e*q1 + e**2*q2)
    K0, K1, K2 = (sp.nsimplify(K.coeff(e, j)) for j in range(3))
    return l, b, K0, K1, K2


def main():
    csv = {}
    for line in open(sys.argv[1]):
        if line[0].isdigit():
            f = line.split(',')
            csv[int(f[0])] = (mp.mpf(f[2]) + mp.mpf(f[3]))/2
    print("# Reflection-fixed line of odd seeds in the volume coordinate (independent of odd_maximum.py). Exact K jets;")
    print("# Gamma(eps) = log(K/K_n)/b^2 = G1 eps + G2 eps^2 + O(eps^3), eps = W(-1).  Quadratic peak vs certified M_n.")
    for n in [int(v) for v in sys.argv[2:]]:
        l, b, K0, K1, K2 = odd_line(n)
        Kn, k1, k2 = mp.mpf(sp.Rational(K0).p)/sp.Rational(K0).q, mp.mpf(sp.Rational(K1).p)/sp.Rational(K1).q, \
            mp.mpf(sp.Rational(K2).p)/sp.Rational(K2).q
        bb = mp.mpf(sp.Rational(b).p)/sp.Rational(b).q
        G1 = k1/Kn/bb**2
        G2 = (k2/Kn - k1**2/(2*Kn**2))/bb**2
        lg = bb**2*G1**2/(4*abs(G2))
        M2 = Kn*mp.exp(lg)
        Mt = csv[n]
        print(f"n={n:2d} K_eps={mp.nstr(k1, 12)} K_epseps={mp.nstr(k2, 12)} Gamma_1={mp.nstr(G1, 10)} Gamma_2={mp.nstr(G2, 10)}"
              f" eps*={mp.nstr(-G1/(2*G2), 6)}  l^9 log(M2/K_n)={mp.nstr(lg*l**9, 10)} (certified {mp.nstr(mp.log(Mt/Kn)*l**9, 10)})"
              f"  (M2-M_n)/(M_n-K_n)={mp.nstr((M2 - Mt)/(Mt - Kn), 4)}", flush=True)


if __name__ == '__main__':
    main()
