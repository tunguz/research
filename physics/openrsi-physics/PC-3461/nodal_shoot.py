"""Certified open-set membership for PC-3461. See NODAL_DOMAINS.md.

Inputs can be Arb balls, integers or decimal strings. A returned statement
applies to the entire input box. Inconclusive is never an exclusion.
"""

from dataclasses import dataclass

from flint import arb as B
from verify_odd_peaks import chart, tails

if not __debug__:
    raise RuntimeError("The Taylor tail bounds require assertions.")


class Inconclusive(ArithmeticError):
    """A time step or input box requires refinement."""


def sign(z):
    return 1 if z > 0 else -1 if z < 0 else 0


def _step(state, amplitude, h, degree, axis):
    """Taylor series in volume x. Count zeros of w using (Q^3 w)'."""
    T = chart(state, amplitude, h, degree, axis)
    D = tails(T, amplitude, h, degree, axis)
    G, Q, W, Y = T
    dg, _, dq, _, dw, dy = D

    def derivative(A):
        return sum(j * a for j, a in enumerate(A)) / h

    end = [sum(G), derivative(G), sum(Q), derivative(Q), sum(W), sum(Y)]
    end = tuple(a + B(0, e) for a, e in zip(end, D))
    if not sign(end[4]):
        raise Inconclusive("step ends too close to a mode zero")

    def poly(A, z, err):
        a = A[-1]
        for c in A[-2::-1]:
            a = a * z + c
        return a + B(0, err)

    def nodes(left, right, depth):
        mid = (left + right) / 2
        z = mid + B(0, (right - left) / 2)
        if poly(G, z, dg) > 0 and poly(Q[1:] if axis else Q, z, dq) > 0:
            if sign(poly(W, z, dw)):
                return 0
            if sign(poly(Y, z, dy)):
                a, b = sign(poly(W, left, dw)), sign(poly(W, right, dw))
                if a * b:
                    return int(a != b)
        if not depth:
            raise Inconclusive("cannot resolve positivity or nodes")
        return nodes(left, mid, depth - 1) + nodes(mid, right, depth - 1)

    return end, nodes(B(0), B(1), 16)


@dataclass(frozen=True)
class Result:
    side: str
    reason: str
    nodes_to_cut: int
    steps: int
    initial_sign: int  # zero means inconclusive or affine


def _start(g, p, K):
    g, p, K = map(B, (g, p, K))
    if not (0 < g < 1 and p > 0 and K > 0 and 729 * K < 32):
        raise ValueError("expected 0<g<1, p>0, 0<K<32/729")
    amplitude = -10 * (K / (2 * g * p) - 2 * (1 - g) * (p - g)) / 3
    state = g, p - 2 * g * (1 - g), B(0), B(1), B(1), -B(3) / 10
    return state, amplitude


def classify(g, p, K, n=None, *, degree=36, max_steps=500):
    """Test the open sides at order n, or singular return alone for n=None.

    A singular return certifies exactly nodes_to_cut interior zeros.
    Raise Inconclusive if the strict tests or time budget do not decide.
    """
    if not ((n is None or (isinstance(n, int) and n >= 0)) and degree >= 6):
        raise ValueError("expected n>=0 or None, and degree>=6")
    state, amplitude = _start(g, p, K)
    if n is None and not sign(amplitude):
        raise Inconclusive("initial sign not separated from the affine locus")
    count = 0
    h = B(1) / 8
    for i in range(1, max_steps + 1):
        for _ in range(12):
            try:
                end, delta = _step(state, amplitude, h, degree, i == 1)
                break
            except (AssertionError, ArithmeticError):
                h /= 2
        else:
            raise Inconclusive("shorten the initial box or increase degree")
        state = end
        count += delta
        G, v, Q, R, w, Y = state
        args = count, i, sign(amplitude)
        if G > 1 and v > 0 and R > 0:
            return Result("escape" if n is None else "high", "escape", *args)
        if n is not None and count > n:
            return Result("high", "nodes", *args)
        if R < 0 and 32 * Q < R**2 and 60 * Q * G < R**2:
            if n is not None and count < n:
                return Result("low", "at most one further zero", *args)
            if w * (-40 * Y - 5 * R * w) > 0:
                return Result(
                    "singular" if n is None else "low", "outgoing mode", *args
                )
        if h < 1:
            h *= 2
    raise Inconclusive("step budget exhausted")


def _faces(cells):
    for cell in sorted(cells):
        for axis in range(3):
            for step in [-1, 1]:
                neighbor = list(cell)
                neighbor[axis] += step
                if tuple(neighbor) not in cells:
                    yield cell, axis, step


@dataclass(frozen=True)
class Boundary:
    order: int
    initial_sign: int
    faces: int
    boundary_sides: tuple[str, ...]
    center_side: str
    high_only_by_escape: bool

    @property
    def proves_detachment(self):
        return any(side != self.center_side for side in self.boundary_sides)

    @property
    def proves_all_later_orders(self):
        return self.proves_detachment and self.high_only_by_escape


def check_shell(origin, pitch, cells, witness, n, **options):
    """Test all exposed faces of a finite union of cubes against a cell center.

    The cell at index (0,0,0) has its lower corner at origin. The cell set
    must be face-connected. Every exposed face must have a strict label.
    Any face opposite the witness label then proves a compact component.
    """
    cells = set(cells)
    origin = tuple(map(B, origin))
    h = B(pitch)
    if n is None or not (
        h > 0
        and len(origin) == 3
        and witness in cells
        and all(len(c) == 3 and all(type(j) is int for j in c) for c in cells)
    ):
        raise ValueError("invalid order, grid or witness")
    seen = {witness}
    queue = [witness]
    while queue:
        cell = queue.pop()
        for axis in range(3):
            for step in (-1, 1):
                other = tuple(
                    i + (step if j == axis else 0) for j, i in enumerate(cell)
                )
                if other in cells and other not in seen:
                    seen.add(other)
                    queue.append(other)
    if cells != seen:
        raise ValueError("grid must be face-connected")
    half = h / 2

    def center(c):
        return [o + i * h + half for i, o in zip(c, origin)]

    point = classify(*center(witness), n, **options)
    xi = point.initial_sign
    for c in cells:
        _, e = _start(*(x + B(0, half) for x in center(c)))
        if not xi or sign(e) != xi:
            raise Inconclusive("grid is not certified in one sign")
    labels = set()
    persistent = point.side == "low" or point.reason == "escape"
    count = 0
    for cell, axis, step in _faces(cells):
        box = [
            x + (step * half if i == axis else B(0, half))
            for i, x in enumerate(center(cell))
        ]
        result = classify(*box, n, **options)
        side = result.side
        persistent &= side == "low" or result.reason == "escape"
        labels.add(side)
        count += 1
    assert labels
    return Boundary(
        n,
        xi,
        count,
        tuple(sorted(labels)),
        point.side,
        persistent and ("high" in labels or point.side == "high"),
    )
