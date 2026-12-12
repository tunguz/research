#!/usr/bin/env python3
"""Check the 36 inequalities every marginal of a Cabello perfect game must satisfy."""
from fractions import Fraction
from itertools import permutations
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / "dual"))
from check_dual import Geometry, hermitian_form


def require(condition, message):
    if not condition:
        raise ValueError(message)


def plane_is_psd(g, index, h):
    u, v = g.planes[index]
    x, xi = hermitian_form(u, u, h, g.algebra)
    y, yi = hermitian_form(v, v, h, g.algebra)
    a, b = hermitian_form(u, v, h, g.algebra)
    require(xi == yi == 0, "Nonreal diagonal of a Hermitian form")
    return x >= 0 and y >= 0 and x*y >= a*a + 3*b*b


def phase_forms():
    # Multiplication by exp(i*pi/3) in the basis (1, i sqrt(3)).
    a, b = 3, 1
    for _ in range(6):
        yield a, b
        require((a-3*b) % 2 == (a+b) % 2 == 0, "Non-integral phase")
        a, b = (a-3*b)//2, (a+b)//2
    require((a, b) == (3, 1), "Phase orbit did not close")


def purity_upper(p):
    x, y, z = p
    return sum(v*v for v in p) + ((4*z-3*x)**2 + (4*y-3*x)**2 + (4*x-3*y)**2)/18


def check_cap():
    require(__debug__, "Run with assertions enabled")
    source = ROOT / "projective/control-game.json"
    g = Geometry(source.parent, source)
    bases, _ = g.algebra.read_game(source)
    sectors = 0
    word_zero_phase = None
    phases = list(phase_forms())
    require(len(set(phases)) == 6 and all(a*a+3*b*b == 12 for a,b in phases), "Invalid six phases")
    pairs = [(0,1), (0,2), (1,2)]
    for i, j, k in permutations(range(3)):
        for a, b in phases:
            h = [0]*9
            h[i], h[k] = -3, 4
            offset = 3 + 2*pairs.index(tuple(sorted((i,j))))
            h[offset:offset+2] = [a, b if i < j else -b]
            possible = {r for n,r in enumerate(g.alice) if plane_is_psd(g,n,h)}
            choices = [[index for index,r in enumerate(basis) if r in possible] for basis in bases]
            require(all(choices), "Some Alice basis has no positive-semidefinite plane")
            # Such a word requires Tr(H G) >= 0 if it is excluded at any Bob input.
            if (i, j, k, a, b) == (0, 1, 2, 3, 1):
                word_zero_phase = [opts[0] for opts in choices]
            sectors += 1
    F = Fraction
    vertices = [(F(1,3),)*3, (F(4,10),F(3,10),F(3,10)), (F(4,11),F(4,11),F(3,11))]
    values = [purity_upper(v) for v in vertices]
    cap = max(values)
    require(word_zero_phase == [0, 0, 0, 1, 1] and sectors == 36, "Control convention mismatch")
    require(cap == F(661,1800) and cap < F(7,19), "Purity ranges failed to overlap strictly")
    return {"one_word_for_H":word_zero_phase, "single_word_forms":sectors,
            "vertex_purity_upper_bounds":[str(v) for v in values],
            "necessary_purity_at_most":str(cap), "private_word_bound_below":"7/19",
            "strict_purity_gap":str(F(7,19)-cap)}


if __name__ == "__main__":
    print(json.dumps(check_cap(), indent=2))
