"""Rational control bounds and phase replay. See four_length.md."""

import argparse
import subprocess
import tempfile
from fractions import Fraction as F
from pathlib import Path
from math import ceil

GRID = 128
SCALE = 2**20


def prices(bin_index, n):
    # For every s,y in a moving cell, z = R^2 / D_min lies in [l,u].
    l = F(bin_index, GRID)**2
    u = (F(bin_index+1, GRID) + F(10, n))**2
    cap = 4 if u < 1 else 6
    ratio = F(343, 100)
    if l:
        ratio = min(ratio, F(49, 12)/l)
    required = [F(0)] * (cap*128+1)
    for i in range(96, cap*128):
        a, b = F(i,128), F(i+1,128)
        w = 8*b/3-2
        if l:
            t = w/(4*l)
        else:
            assert u < 1
            t = (4-a)/(1-u)
        if u < 1:
            t = min(t, (4-a)/(1-u))
        if a > 4:
            t = max(t, (a-4)/(u-1))
        v = max(0, min(F(25,2), t*(w-2*l*t)))
        # With the extra linear majorant ratio*m, an interval bound
        # v <= ratio*a costs v at each end. Otherwise use the linear one.
        va, vb = (v, v) if v <= ratio*a else (ratio*a, ratio*b)
        required[i] = max(required[i],va)
        required[i+1] = max(required[i+1],vb)

    # Choose a linear majorant on each unit interval, then take the upper
    # concave hull. This part only proposes numbers for the exact check.
    raw = list(map(float, required))
    hull = []
    for i, v in enumerate(raw):
        while len(hull) >= 2:
            j, k = hull[-2:]
            if (raw[k]-raw[j])*(i-k) > (v-raw[k])*(k-j):
                break
            hull.pop()
        hull.append(i)
    p = [0.]*(cap+1)
    for j in range(cap):
        i, k = next((a,b) for a,b in zip(hull,hull[1:]) if a <= 128*j+64 <= b)
        for r in (j, j+1):
            p[r] = max(p[r],raw[i]+(raw[k]-raw[i])*(128*r-i)/(k-i))
    q = p.copy()
    for j in range(1,cap):
        q[j] = max(((m-j)*p[i]+(j-i)*p[m])/(m-i)
                   for i in range(j+1) for m in range(j+1,cap+1))
    # A tiny strictly concave correction absorbs integer rounding.
    z = [ceil(v*SCALE)+2+j*(cap-j) for j,v in enumerate(q)]
    assert all(0 <= w <= 32*SCALE for w in z)
    assert all(2*b >= a+c for a,b,c in zip(z,z[1:],z[2:]))
    for i, v in enumerate(required):
        j = min(i//128,cap-1)
        r = i-128*j
        assert ((128-r)*z[j] + r*z[j+1])*v.denominator >= v.numerator*128*SCALE
    return [cap, *z, *([0]*(6-cap))]


def time_cost(e, limit):
    """Upper integral of the Riccati multiplier. See four_length.md §6."""
    from math import isqrt

    c, d, p, R = F(35, 12), F(35, 48), F(10, 3), F(401, 200)
    b = c*c-d
    assert p > d*max(e*e, R*R)
    # Beyond 18 in either direction the optimizer is capped.
    assert 18 > c*R and (18-c*e)**2+p-d*e*e > b*(R+e)**2
    n = 1024
    scale = 10**9

    def dist(x, y):
        return max(0, x, -y)

    total = 0
    for i in range(-18*n, 18*n):
        x, y = F(i, n), F(i+1, n)
        z = (dist(x+c*e, y+c*e)**2+p-d*e*e)/b
        lower = F(isqrt(z.numerator*scale**2//z.denominator), scale)
        if lower >= R+e:
            v = (R+e)/(dist(x-c*R, y-c*R)**2+p-d*R**2)
        else:
            # Relax the cap, including in cells that straddle it.
            denom = 2*(b*lower-c*y-b*e)
            assert denom > 0
            v = 1/denom
        total += ceil(v*scale)
    tails = (R+e)*(1/(18-c*R)+1/(18+c*R))
    integral = F(total, n*scale)+tails
    assert integral < limit
    print("PASS phase integral for e =", e, "below", limit, flush=True)


def constants():
    from math import factorial

    def exp_bounds(t):
        terms = [t**i/factorial(i) for i in range(65)]
        assert t < 65
        return sum(terms), sum(terms)+terms[-1]*t/(65-t)

    # Slope test at 5/8.
    shifts = [-F(1, 2), -F(7, 8), -F(1, 8), F(1), F(1, 16), F(7, 16)]
    assert sum(shifts) == 0 and sum(x*x for x in shifts) == F(285, 128)
    maximum = sum(x*x/(1+2*x/3) for x in shifts)
    assert maximum == F(203337, 68200) < 3
    assert maximum*8/27 == F(7531, 8525)
    assert (F(7531, 8525)*F(6, 5))**2 < F(9, 8)
    assert F(3, 2)*(1+F(16, 11)+F(16, 31)-F(8, 3)) == F(311, 682)
    assert F(2, 3)*(F(1415, 1000)*F(311, 682)-F(2, 3)) < -F(1, 100)

    # Two scalar comparisons give r <= R after time 4.
    R = F(401, 200)
    exp_lower = exp_bounds(F(15, 16)*F(2236, 1000))[0]
    assert F(2236, 1000)**2 < 5
    assert 3*(exp_lower+1)**2 < 5*(exp_lower-1)**2
    assert F(8, 100)*801 < exp_bounds(F(17, 4))[0]
    assert (F(108, 100)/F(92, 100))**2 > F(4, 3)
    assert F(141421, 100000)**2 < 2 < F(141422, 100000)**2
    assert exp_bounds(4*F(141422, 100000))[1] < 4*51*F(141421, 100000)
    assert 204 + 64*51*exp_bounds(F(28))[1] < 5*10**15
    assert 51 < exp_bounds(F(4))[0]
    assert F(1, 4)-F(1, 96) > F(235, 1000)
    assert 51/F(235, 1000) < exp_bounds(F(11, 2))[0]
    assert 5*10**15 < exp_bounds(F(37))[0]
    assert 8*(exp_bounds(F(5))[0]+1)**2 < 9*(exp_bounds(F(5))[0]-1)**2
    assert 6+F(4, 9)+F(12, 5)*(6+F(38, 3)*4+F(35, 8)*(3+R)) < 196
    print("PASS stationary response and proper-time constants", flush=True)


def execute(jobs):
    constants()
    time_cost(F(1, 32), F(56, 5))
    time_cost(F(2), F(128, 5))
    n = 1024
    table = [prices(k, n) for k in range(2*GRID)]
    print("PASS exact phase bounds for", len(table), "ratio intervals", flush=True)
    with tempfile.TemporaryDirectory() as directory:
        binary = Path(directory) / "length"
        subprocess.run(["c++", "-std=c++17", "-O3", "-ffp-contract=off",
                        str(Path(__file__).with_suffix(".cpp")), "-o", binary], check=True)
        text = f"{n} {GRID} {SCALE}\n" + "".join(
            " ".join(map(str, row))+"\n" for row in table)
        subprocess.run([binary, str(jobs)], input=text, text=True, check=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, choices=range(1,33), default=4)
    execute(parser.parse_args().jobs)
