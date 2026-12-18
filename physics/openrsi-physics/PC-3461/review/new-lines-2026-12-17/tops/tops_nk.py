r"""Size of the Taylor coefficients of the profile on the reflection-fixed line (Z units), as an indicator of the
radius a Newton-Kantorovich argument around the constant profile can reach.  FLOATING POINT of exact rationals.
Uses a copy of PROJECT/odd_maximum.py whose generator also yields mean(F_r^2), mean(U_r^2) (dX/2 means) and the
relative weighted norm of the mode coefficient W_r (odd_maximum_norms.py, made by sed from odd_maximum.py).
Indicator: rho_r = (|F_1| / |F_r|)^(1/(r-1)) in Z units (first r-1 entries), and the root-test radius of |F_r|.
Make the copy first (in the scripts folder):  sed -e "s/        yield k\[r\] \/ b/        yield k[r] \/ b, mean(F[r] * F[r]), mean(U[r] * U[r]), mean(W[r] * W[r] * A**3) \/ mean(J * J * A**3)/" PROJECT/odd_maximum.py > odd_maximum_norms.py
Run: python3 tops_nk.py n:D [n:D ...] > tops_nk.txt"""
import sys
import mpmath as mp
import os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from odd_maximum_norms import coefficients
mp.mp.dps = 30
print("# n  |F_1|_2 (Z units)  |F_2|_2  rho_2=|F_1|/|F_2|  ... (|F_1|/|F_r|)^(1/(r-1)) for r = 2..6 | root test |F_r|^(-1/r) last")
for arg in sys.argv[1:]:
    n, D = (int(v) for v in arg.split(':'))
    l = n + 3
    sc = 2*l + 1
    Fn = []
    for r, (k, f2, u2, w2) in enumerate(coefficients(n, D), 1):
        Fn.append(mp.sqrt(mp.mpf(int(f2.p))/int(f2.q))*mp.mpf(sc)**(mp.mpf(r)/2))
    rho = [(Fn[0]/Fn[r-1])**(mp.mpf(1)/(r-1)) for r in range(2, min(D, 6) + 1)]
    root = Fn[-1]**(-mp.mpf(1)/D)
    print(f"{n:3d}  {mp.nstr(Fn[0],6)}  {mp.nstr(Fn[1],6)}  " + ' '.join(mp.nstr(v, 4) for v in rho) + f" | {mp.nstr(root,4)}",
          flush=True)
