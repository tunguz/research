"""Evaluate the polynomial recursions from EvansConstruct, EvansInner and
EvansArbOuter at both exact rates using Arb. This is external evidence for
SmallResiduals. It is not a Lean proof of that hypothesis.

The inputs here are the literal tables in the Lean files. The ordinary
solver is used only at the end, to test inclusion in its starting boxes.
"""
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import re

from flint import arb as R, arb_mat as M, ctx

LEAN = Path(__file__).resolve().parents[3] / "lean"
ARRAYS = (LEAN / "EvansArbData.lean").read_text()
FAMILY = (LEAN / "EvansArbFamily.lean").read_text()


def integers(source, name, size):
    m = re.search(r"^def " + name + r" .*? :=\s*!\[([^\]]+)\]", source, re.M)
    if not m:
        raise ArithmeticError("Missing literal vector " + name)
    values = [int(s.strip()) for s in m[1].split(",")]
    if len(values) != size:
        raise ArithmeticError("Unexpected vector length")
    return values


def matrices(inner, k, w):
    stem = "inner" if inner else "outer"
    denominators = integers(ARRAYS, stem + "Den", 17)
    mono = (R(1), 1 / k, k, w / k, w, w**2)
    ans = []
    for degree, denominator in enumerate(denominators):
        spec = ARRAYS.split("def " + stem + str(degree) + " :", 1)[1]
        entries = spec.split("![", 1)[1].split("]]", 1)[0] + "]"
        rows = re.findall(r"\[([^\]]*)\]", entries)
        if len(rows) != 20 or denominator <= 0:
            raise ArithmeticError("Incomplete coefficient table")
        a = M(20, 20)
        for i, row in enumerate(rows):
            if not row:
                continue
            for atom in row.split("⟩, ⟨"):
                j, m, v = map(int, atom.strip("⟨⟩").split(","))
                a[i, j] = a[i, j] + R(v) * mono[m] / denominator
        ans.append(a)
    return ans + [M(20, 20)]


def denominator(inner, k):
    a = list(map(R, integers(FAMILY, "base", 16))) + [R(0), R(0)]
    if inner:
        return [
            (a[j] + (a[j - 1] / k if j else R(0))) / a[0] / 125000**j
            for j in range(18)
        ]
    return [a[15 - j] / a[15] / 16**j if j <= 15 else R(0) for j in range(18)]


def inner_maps(k):
    # Scaled lower-left block, followed by the spectral polynomials in L.
    L, I = M(20, 20), M(20, 20)
    for i in range(20):
        I[i, i] = 1
    for i in range(10):
        L[i, 10+i] = 1
    L[10, 4], L[10, 7] = -R(325)/1026, -R(130)/171
    L[14, 4], L[14, 7] = R(2)/3, -R(4)/5
    L[17, 4], L[17, 7] = -R(5)/18, R(1)/3
    for i in (5, 6, 8, 9):
        L[10+i, i] = 1
    Z = L * L * L * L
    P = Z * (I + L) / 2
    W = ((I - Z) * (I + L + L*L + L*L*L) + (Z - P)/2) / k
    place = M(20, 5)
    for j, i in enumerate((4, 5, 6, 8, 9)):
        place[i, j] = 1
    return P, W, place


def ingoing(k, c, f):
    # R_d is the exact residual numerator after removing t^(d+1).
    P, W, place = inner_maps(k)
    r, value = [M(20, 5) for _ in f], M(20, 5)
    v = R(1)/125000
    zero = M(20, 5)
    for d in range(130):
        u = P * place if d == 0 else (P * r[0]) / (v*d)
        y = c[0]*u + r[0]
        z = W*y
        value += u + z
        # Take the tail polynomial, using the exact zero constant term.
        r = [
            (r[j+1] + c[j+1]*u - y*f[j+1] if j < 17 else zero)
            + c[j]*z - z*(v*(d+1)*f[j]) for j in range(18)
        ]
    u = (P * r[0]) / (130*v)
    r = [r[j] + c[j]*u - u*(130*v*f[j]) for j in range(18)]
    if any(not x.contains(0) for x in (P*r[0]).entries()):
        raise ArithmeticError("Final projected residual")
    return value + u, r


def normalizable(w, c, f):
    # Junction.ttLift with the outer inverse scaling on both blocks.
    a = M(20, 5)
    for j, i in enumerate((1, 3, 4, 6, 7)):
        a[i, j] = 1
    a[0, 2], a[0, 4] = R(14)/19, R(112)/19
    a[2, 2], a[2, 4] = -w/24, -w/3
    a[5, 0] = -19*w/336
    a[8, 2], a[8, 3], a[8, 4] = 19*w**2/2688, -R(1)/4, 19*w**2/336 + R(1)/2
    a[9, 0], a[9, 1] = -19*w/1344, -19*w/112
    m = M(20, 20)
    for i, scale in enumerate((1, 1, 2, 2, 1, 2, 2, 4, 4, 4)):
        m[i, i], m[i, 10+i] = -2, -1
        for j in range(5):
            a[i, j] = a[i, j] * scale
            a[i+10, j] = -2*a[i, j]
    r = [x*a for x in c]
    for n in range(1, 117):
        u = (r[0] + (m*r[0])/(n+2))/n
        a += u
        r = [r[j+1] - r[0]*f[j+1] + c[j]*u for j in range(17)] + [M(20, 5)]
    return a, r


def audit(rate, inner):
    w = R(rate) / (R(19)/14).sqrt()
    k = w * (R(2793)/16900).sqrt()
    c, f = matrices(inner, k, w), denominator(inner, k)
    value, residual = ingoing(k, c, f) if inner else normalizable(w, c, f)
    limits = R(74 if inner else 58) / 10**55
    masses = [sum(max(abs(a[i, j]).upper() for i in range(20)) for a in residual)
              for j in range(5)]
    if not all(m < limits for m in masses):
        raise ArithmeticError(("Residual cap", inner, masses))
    # Check the rational majorants, then use the entire errorCap from
    # Route at lo/hi, including any slack beyond the column estimate.
    if inner:
        degree, cap = 130, R(11)/10**50
        v = R(1)/125000
        margin = degree*v/(R(37)/5) - R(68)/10**6
    else:
        degree, cap = 116, R(17)/10**56
        margin = R(116) - R(103)/10
    import evans
    from lean_boxes import collar_bound

    # Recreate the exact starting boxes used in lean_boxes.py at its
    # working precision. Recompute the input rate at that precision too.
    oldprec = ctx.prec
    try:
        ctx.prec = 448
        lam = R(rate) / (R(19)/14).sqrt()
        v = R("0.000008") if inner else R(1)/16
        with redirect_stdout(StringIO()):
            box = evans.endpoint(lam, inner, degree, v, evans.system(lam, inner),
                                 extra_bound=collar_bound)
    finally:
        ctx.prec = oldprec
    for j, mass in enumerate(masses):
        if not mass/margin < cap:
            raise ArithmeticError(("Error cap", inner, j))
        for i in range(20):
            # Adding cap as a scalar avoids first rounding an extra
            # ball radius up to Arb's fixed radius precision.
            if not abs(value[i, j] - box[i, j].mid()) + cap < box[i, j].rad():
                raise ArithmeticError(("Starting box", i, j))
    print(rate, "inner" if inner else "outer",
          "column mass bounds", " ".join(m.str(9) for m in masses))
    print("All 100 entries with the full Lean error cap fit the 448-bit starting box.")


if __name__ == "__main__":
    ctx.prec = 640
    for rate in ("0.00282020163615369383", "0.00282020163615369385"):
        for inner in (True, False):
            audit(rate, inner)
