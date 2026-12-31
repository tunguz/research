"""Exact homogeneous two-state cubic walk rows, including reversals.

The traces a,b,c = trA,trB,trC and pair coefficients d,e,f,g,h,i =
detA,detB,detC,trAB,trAC,trBC satisfy f=c^2/2 for a vanishing t^2.
Return rows over (a,b,r,d,e,g,h,i), where c=2r.
"""

from flint import fmpz_mpoly_ctx

from scripts.onsager_two_state import canonical

RING = fmpz_mpoly_ctx.get(("a", "b", "r", "d", "e", "g", "h", "i"))
a, b, r, d, e, g, h, i = RING.gens()
c, f = 2 * r, 2 * r * r
G, H, I = g - a * b, h - a * c, i - b * c
BD = b * d
ZERO, ONE = RING.constant(0), RING.constant(1)


def times_a(u, x, y, z):
    return -d * x + G * y - BD * z, u + a * x + b * y + g * z, a * y + d * z, -y


def times_b(u, x, y, z):
    return -e * y, -e * z, u + b * y, x + b * z


def commute(values, multiply, trace, cross):
    # (u + v C) X = u X + c v X + (tr(XC) - c tr X)v + (tr(X) v - v X) C
    u, v = values[:4], values[4:]
    ux, vx = multiply(*u), multiply(*v)
    return tuple(x + c * y + cross * z for x, y, z in zip(ux, vx, v)) + tuple(
        trace * z - y for y, z in zip(vx, v)
    )


def straight(values):
    return commute(values, times_a, a, H)


def turn(values):
    return commute(values, times_b, b, I)


def reverse(values):
    u, v = values[:4], values[4:]
    return tuple(-f * y for y in v) + tuple(x + c * y for x, y in zip(u, v))


def row_trace(stop, *, turn_limit=None):
    """Traces with trace(C)=2r and first ray +1 fixed.

    An optional limit retains walks with at most this many B transitions,
    counting the transition back to the fixed ray as well.
    """
    front = {((1, 0, 0, 1), 0): (ONE,) + (ZERO,) * 7}
    out = {}
    for n in range(2, stop + 1):
        nxt = {}
        while front:
            ((x, y, z, hd), count), values = front.popitem()
            bend = None
            for j in (1, -1, 2, -2, 3, -3):
                sign = 1 if j > 0 else -1
                axis = abs(j)
                xx = x + (sign if axis == 1 else 0)
                yy = y + (sign if axis == 2 else 0)
                zz = z + (sign if axis == 3 else 0)
                if abs(xx) + abs(yy) + abs(zz) > stop - n:
                    continue
                new_count = count
                if j == hd:
                    value = straight(values)
                elif j == -hd:
                    value = reverse(values)
                else:
                    if turn_limit is not None:
                        if count >= turn_limit:
                            continue
                        new_count += 1
                    if bend is None:
                        bend = turn(values)
                    value = bend
                key = canonical(xx, yy, zz, j), new_count
                old = nxt.get(key)
                nxt[key] = value if old is None else tuple(u + v for u, v in zip(old, value))
        front = nxt
        if n % 2 == 0:
            total = (ZERO,) * 8
            for hd, multiply in ((1, straight), (-1, reverse), (2, turn)):
                last = 0 if turn_limit is None else turn_limit - int(hd == 2)
                for count in range(last + 1):
                    values = front.get(((0, 0, 0, hd), count))
                    if values is not None:
                        total = tuple(x + y for x, y in zip(total, multiply(values)))
            u, v, w, x, y, z, p, q = total
            if q:
                raise ArithmeticError("uncancelled tr(ABC) term")
            out[n] = 2 * u + a * v + b * w + g * x + c * y + h * z + i * p
    return out
