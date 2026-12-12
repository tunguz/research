"""Independent checks for LENS_SPACES.md. Run from the PC-3461 directory."""
from itertools import product
from math import gcd
from pathlib import Path
import subprocess
import sys

import sympy as sp


def require(test, label):
    if not test:
        raise AssertionError(label)


def zero(expr, label):
    for entry in expr if isinstance(expr, sp.MatrixBase) else [expr]:
        require(sp.cancel(entry) == 0, (label, entry))


def axis_identities():
    # Use arbitrary jets with the vector held fixed. a is A' at the axis.
    x, p, dp, a, w, dw, g = sp.symbols("x p dp a w dw g", nonzero=True)
    P, A, W = p+dp*x, a*x, w+dw*x
    eta = sp.Matrix([1, W])
    H = P*eta*eta.T + sp.diag(0, A/P)
    V = sp.Matrix([-w, 1])
    zero(H.subs(x, 0)*V, "kernel")
    # The squared factor 4p/a^2 is insensitive to the sign of a.
    norm = (V.T*H*V)[0]*4*p/a**2
    zero(a*norm.diff(x).subs(x, 0)-4, "regular generator")
    zero((P/g*eta.dot(V)).subs(x, 0), "angular one-form smoothness")
    # At a single-spin end use P=dp*x before taking the limit.
    single = sp.diag(dp*x, a/dp)
    zero(single.det()-A, "other circle at single spin")
    zero(a*single[0, 0].diff(x)*4/(a*dp)-4, "single-spin normalization")
    print("PASS  both regular-axis derivative products, kernel and one-form", flush=True)


def angular_identities():
    # No assumption of an affine warp. The real map is written in the
    # adapted basis, and the two signed rods in that same basis.
    p, w, a, g, u, k = sp.symbols("P w A G u k", nonzero=True)

    def pair(P, W, A, G, U):
        eta = sp.Matrix([0, 1, W])
        return sp.diag(1/A, 0, A/P) + P*eta*eta.T, sp.Matrix([-U, 0, 0]) + P/G*eta

    gamma, h = pair(p, w, a, g, u)
    reflected, form = pair(p, -w, a, g, -u)
    J = sp.diag(-1, 1, -1)
    zero(J.T*reflected*J-gamma, "reflected metric")
    zero(J.T*form-h, "reflected pair")
    zero(gamma.inv()*(h+sp.Matrix([u, 0, 0]))*g-sp.Matrix([0, 1, 0]), "rotation")
    zero(gamma.det()-1, "volume")
    # Extra reflection at K=0 in shear gauge.
    E = sp.diag(1, 1, -1)
    zero((E.T*gamma*E-gamma).subs(w, 0), "single-spin metric")
    zero((E.T*h-h).subs(w, 0), "single-spin one-form")
    # Simultaneous inversion restores the base-orientation sign globally.
    C = sp.diag(1, -1, -1)
    zero(C.T*gamma*C-gamma, "simultaneous inversion")
    zero(C.T*h-sp.Matrix([-u, -p/g, -p*w/g]), "angular sign only")
    # Check twist on the angular block directly.
    lprime = sp.Symbol("Lprime")
    dh = sp.Matrix([0, lprime, lprime*w+(p/g)*k/(g*p**2)])
    zero(h.dot(sp.Matrix([1, 0, 0]).cross(dh))+k/g**3, "twist")
    m, n, t, s = sp.symbols("wm wp tm tp")
    rods = sp.Matrix([[-m*t, -n*s], [t, s]])
    reversed_rods = sp.Matrix([[n*s, m*t], [s, t]])
    zero(rods.det()-s*t*(n-m), "rod independence")
    zero(sp.diag(1, -1)*rods-reversed_rods*sp.Matrix([[0, -1], [-1, 0]]), "rod exchange")
    print("PASS  arbitrary warped profiles, rotation, signed rod exchange and base reversal", flush=True)


def finite_examples(max_order=128):
    # Enumerate actual subgroups, then compare every phase permutation.
    # Unitary conjugacy is tested separately by comparing unordered spectra
    # for every generator of every target group. No floating point roots.
    total = generators = 0
    for n in range(1, max_order+1):
        units = [q for q in range(n) if gcd(q, n) == 1]
        graphs = {q: frozenset((t, (t*q) % n) for t in range(n)) for q in range(n)}
        require(len(set(graphs.values())) == n, n)
        for q, graph in graphs.items():
            free = all(a and b for a, b in graph if a or b)
            require(free == (q in units), ("axis stabilizer", n, q))
        spectra = {}
        for r, j in product(units, repeat=2):
            key = tuple(sorted((j, (-j*r) % n)))
            spectra.setdefault(key, set()).add(r)
            generators += 1
        for q in units:
            total += 1
            inv = pow(q, -1, n)
            images = spectra[tuple(sorted((1 % n, -q % n)))]
            require(images == {q, inv}, ("spectrum", n, q, images))
            for swap, s1, s2 in product((True, False), (1, -1), (1, -1)):
                image = frozenset(((s1*(b if swap else a)) % n, (s2*(a if swap else b)) % n)
                                  for a, b in graphs[q])
                expected = s1*s2*(inv if swap else q) % n
                require(image == graphs[expected], ("signed action", n, q, swap, s1, s2))
    print(f"PASS  all {total} unit labels for orders 1..{max_order}, all eight signed actions, "
          f"{generators} unitary generator tests, and rejection of non-units", flush=True)


if __name__ == "__main__":
    print("SymPy", sp.__version__, flush=True)
    axis_identities()
    angular_identities()
    finite_examples()
    for name in ("check_positive_isometries.py", "check_geometry.py", "check_spacetime_flow.py"):
        print(name, flush=True)
        subprocess.run([sys.executable, "-B", name], cwd=Path(__file__).resolve().parent,
                       check=True)
