"""Large-n checks of the closed forms of README section 3.3.  FLOATING POINT (mpmath, exact factorials).
  * ratio Theta_c'(K_n) / (dnu/dK) with dnu/dK = 10/(b^2 (2n+7) K_hom'(m_n))  (-> 1);
  * l^2 I_00 with I_00 = int P_l^3 = 2 (l!)^3/(3l+1)! ((3l/2)!/((l/2)!^3))^2 (l even)  (-> 4/(sqrt3 pi));
  * the odd-order gradient g_across(K_n) from the sheet formula, divided by gamma^(3/2)  (-> 13/(5 sqrt3 pi));
    exact sheet data in closed form: a = -48m/(lam(lam-2)(lam-6)), d = -48 m (13lam-8) I_00/((lam-2)(3lam-8)N_3),
    N_3 = 2 (l+3)!/((2l+1)(l-3)!), dG = d + a, dP = -a b lam + 2(1-2m)(d+a), tilt (per u): dG=-1, dP=-(2/3)(1-b).
Run: python3 tops_asym.py > tops_asym.txt"""
import mpmath as mp
import tops_seed as S
mp.mp.dps = 40
f = mp.factorial
print("# n l  Theta_c'/(dnu/dK)  l^2 I_00 (limit %.6f)  g_across/gam^1.5 (limit %.6f)  g_across" %
      (4/(mp.sqrt(3)*mp.pi), 13/(5*mp.sqrt(3)*mp.pi)))
for n in list(range(0, 12)) + [15, 21, 31, 41, 61, 81, 121, 161, 201]:
    l = n + 3; lam = l*(l + 1)
    b = mp.mpf(10)/(3*lam - 8); m = (1 - b)/3
    K = 8*m**3*(1 - m)**2*(1 - 2*m)
    dKdm = 8*(3*m**2*(1 - m)**2*(1 - 2*m) - 2*m**3*(1 - m)*(1 - 2*m) - 2*m**3*(1 - m)**2)
    dnudK = 10/(b**2*(2*n + 7)*dKdm)
    Tp = S.theta_c_slope(K)
    line = "%3d %3d  %.6f" % (n, l, Tp/dnudK)
    if n % 2:
        I00 = 2*f(l)**3/f(3*l + 1)*(f(3*l//2)/f(l//2)**3)**2
        N3 = 2*f(l + 3)/((2*l + 1)*f(l - 3))
        a = -48*m/(lam*(lam - 2)*(lam - 6))
        d = -48*m*(13*lam - 8)*I00/((lam - 2)*(3*lam - 8)*N3)
        Ke = dKdm*d
        P0 = 2*m*(1 - m)
        dG, dP = d + a, -a*b*lam + 2*(1 - 2*m)*(d + a)
        mp_ = S.upper_root(K); gam = mp.sqrt(3*mp_ - 1)
        J = mp.matrix([[0, gam**1.5], [gam**2, -2*gam**1.5]])
        Ji = J**-1
        cK = mp.matrix([1/m, (1 - 2*m)/(m*(1 - m))])/dKdm
        Ye = Ji*(mp.matrix([dG/m, dP/P0]) - cK*Ke)
        Yt = Ji*mp.matrix([-1/m, -(2*(1 - b)/3)/P0])
        nrm = mp.matrix([-Yt[1], Yt[0]]); nrm = nrm/mp.norm(nrm)
        g = -Tp*Ke/abs(nrm[0]*Ye[0] + nrm[1]*Ye[1])
        line += "  %.6f  %.6f  %+.6e" % (l**2*I00, g/gam**1.5, g)
    print(line, flush=True)
