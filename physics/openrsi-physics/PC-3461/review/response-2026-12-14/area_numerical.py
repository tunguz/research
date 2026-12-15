"""Numerical comparison of the tilted order-zero solutions with equal-charge Kerr.
Run with the existing 2026-12-14 collocation solver, NumPy and mpmath.
"""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[2]/"research"))
from physics import Solver, kerr, standard, quadrature, mp, np

mp.mp.dps = 80


def compare(s, a, tau):
    i = s.mid
    def constraints(g):
        u,v = s.D1[i].copy(), s.D3[i].copy()
        v[i] -= tau
        return np.array([u.dot(g)-a*tau, v.dot(g)], dtype=object), np.vstack([u,v])
    m0 = mp.mpf(3)/14
    guess = m0+tau*(a*s.x+s.x**3/28)
    g,_ = s.solve(guess,constraints,maxit=10,tol=mp.mpf("1e-56"))
    f = s.diagnostics(g)
    assert min(g)>0 and min(f['P'])>0 and min(f['Q'][1:-1])>0 and min(f['G3'])>0
    area,jm,jp = quadrature(g,f["P"],f["Q1"],f["K"][i])
    def match(m,z):
        _,l,r = kerr(m,z)
        return l-jm,r-jp
    m,z = mp.findroot(match,(m0, (a+mp.mpf(3)/140)*tau))
    ak,l,r = standard(m,z)
    assert max(abs(l-jm),abs(r-jp))<mp.mpf("1e-60")
    exact = mp.mpf(3683)/1805895000-13*a/123750
    rate = (area/ak-1)/tau**4
    E = max(map(abs, f['E']))
    assert E < mp.mpf("1e-23") and abs(rate/exact-1)<mp.mpf('.001')
    print(' '.join(mp.nstr(x,14) for x in (a,tau,rate,exact,E)), flush=True)


if __name__=="__main__":
    print("a tau ratio_minus_one_over_tau4 predicted_limit max_abs_E")
    solver = Solver(32)
    for a in ('0','.01','.03'):
        for tau in ('.02','.01'):
            compare(solver,mp.mpf(a),mp.mpf(tau))
