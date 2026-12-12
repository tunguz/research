"""Exact marginal and slope cover with arbitrary anchor-anchor coherence."""
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as F
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent


def load(name, filename):
    spec = spec_from_file_location(name, HERE.parent / filename)
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


diagonal = load("diagonal_certificate", "diagonal/verify.py")
disks = load("coherent_disks", "disks/coherent.py")
require = diagonal.require
STEPS = 100


class Trace(diagonal.Moment):
    def __init__(self, k, l, d, low, high):
        super().__init__(k, l, d)
        self.low, self.high = low, high

    def excludes(self, a, b, z, h):
        upper = a*(self.x+1)+b*(self.y+1)
        if upper >= h*self.d:
            return False
        base, left, right, cross = self.cubic
        trace, coupling = self.cost
        slack = h*h*base + a*a*left + b*b*right + a*b*cross - trace*upper*h - coupling*z*z
        c = a*a*self.x + b*b*self.y + a*b*(self.x+self.y-self.d) + z*z*self.d
        if c >= 0:
            return self.low.denominator*slack + self.low.numerator*self.x*self.y*c > 0
        return self.high.denominator*slack + self.high.numerator*(self.x+1)*(self.y+1)*c > 0


def plane(x, y, d, n, groups, strength):
    # Uniform lower bound on the critical squared radius, including x=0.
    threshold = (F(x*x, y+1)+strength*x)/(d*(1-strength))
    P = threshold*F(10**9-1,10**9)
    p,h = P.as_integer_ratio()
    n2 = n*n
    out = []
    for group in range(groups):
        first, past = group*n//groups, (group+1)*n//groups
        maximum = 0
        for j in reversed(range(first,n)):
            if 4*p*j*j > h*(n2+j*j):
                continue
            for i in range(first,min(j+1,past)):
                rs = (i+1)*(j+1)
                t1, t2 = x*n2-d*rs, x*x*n2-d*d*rs
                if t1 > 0:
                    factor = t1 if t2 >= 0 else (x+1)*n2-d*i*j
                    gap = 4*factor*t2 - (x+1)*(y+1)*d*n2*(i+j+2)**2
                    gain = x*y*n2*(4*x*n2+d*max(0,j-i-1)**2)
                    if strength.denominator*gap + strength.numerator*gain > 0:
                        continue
                if 4*p >= h and 4*p*j*j >= h*n2:
                    lhs = (2*(i+1)**2+n2)*h-4*p*n2
                    if lhs <= 0 or lhs*lhs*j*j <= n2*(4*p*n2-h*j*j)*(4*p*j*j-h*n2):
                        continue
                break
            else:
                continue
            # The larger slope, smaller slope and radius are the only inputs
            # retained later. Within this group keep their undominated bounds.
            if i == 0:
                out.append((j+1, past, None))
                break
            width = min(F((i+j)*(i*j+n2), 4*n*i*j), F(2*n2+i*i, 4*i*n))
            if width > maximum:
                out.append((j+1, past, width))
                maximum = width
    return out


def covered(k, l, d, emin, emax, n, groups):
    e, E = F(emin, STEPS), F(emax, STEPS)
    left = Trace(k, l, d, e*e, E*E)
    if 4*(k+l+2) <= 3*d or left.excludes(1, 1, 0, 1):
        return True
    if n == 0:
        return False
    right = Trace(l, k, d, e*e, E*E)
    us = plane(k, l, d, n, groups, e*e)
    vs = plane(l, k, d, n, groups, e*e)
    x, X, y, Y = (F(i,d) for i in (k,k+1,l,l+1))
    # A disk contradiction at larger upper widths also applies to every
    # pair it dominates. Only successful bounds enter this cache.
    certified = []
    for s, r, u in us:
        for t, q, v in vs:
            if left.excludes(s*s,t*t,0,n*n):
                continue
            if left.tilted(r,s,t,n) or right.tilted(q,t,s,n):
                continue
            if u is None or v is None or min(k,l) == 0:
                return False
            if any(U >= u and V >= v for U,V in certified):
                continue
            bounds = (x,X,y,Y,e,E,u,v)
            if (any(disks.cauchy(*bounds,h) for h in (1, F(3,4), F(4,3)))
                    or any(disks.chord(*bounds,a,b) for a,b in disks.suggest(*bounds))):
                certified.append((u,v))
                continue
            return False
    return True


def check_row(row):
    require(covered(*row), f"surviving box {row}")
    return 1


def main():
    rows = json.loads((HERE / "cells.json").read_text())
    cells = {}
    volume = F(0)
    for row in rows:
        require(len(row)==7 and all(type(t) is int for t in row), "seven integer fields")
        k,l,d,a,b,n,g = row
        require(d >= 12 and 0 <= l <= k and 6*(k+1) <= 5*d
                and 0 <= a < b <= STEPS and (n == g == 0 or 1 <= g <= n),
                "population, coherence and slope intervals")
        cells.setdefault((k,l,d), []).append((a,b))
        volume += F(b-a, STEPS*d*d*(2 if k == l else 1))
    require(volume == F(25,72), "ordered triangular prism volume")
    # Sweep the finitely many coherence boundaries. Within each slab a
    # dyadic tree of closed population cells must cover the ordered triangle.
    ticks = sorted({0,STEPS} | {v for bounds in cells.values() for ab in bounds for v in ab})
    deepest = max(d for _,_,d in cells)
    used = set()
    for lower,upper in zip(ticks,ticks[1:]):
        stack = [(k,l,12) for k in range(10) for l in range(k+1)]
        while stack:
            k,l,d = stack.pop()
            found = [(a,b) for a,b in cells.get((k,l,d),()) if a <= lower and upper <= b]
            if found:
                used.update((k,l,d,a,b) for a,b in found)
            else:
                require(d < deepest, f"gap at {(k,l,d,lower,upper)}")
                stack.extend((2*k+i,2*l+j,2*d) for i,j in product(range(2),repeat=2)
                             if 2*l+j <= 2*k+i)
    require(len(used) == len(rows), "unique reachable cells")
    with ProcessPoolExecutor(max_workers=4) as pool:
        count = sum(pool.map(check_row, rows, chunksize=4))
    print(f"PASS {count} closed population/coherence cells, all 0 <= e <= 1, "
          f"finest population side 1/{deepest}.", flush=True)


if __name__ == "__main__":
    main()
