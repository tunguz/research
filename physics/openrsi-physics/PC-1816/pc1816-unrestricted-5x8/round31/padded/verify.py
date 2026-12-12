"""Exact all-tilt trace obstruction at block eigenvalues 5,10 and repeated eigenvalue 6."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations_with_replacement, product


CLEAN_CAP = F(25, 72)
DET_G = 300
TICKS = 16
SHELL = 5
CUTS = (F(0), F(1, 10), F(1, 5), F(3, 10), F(2, 5), F(1, 2), F(2, 3))


def upper_dot(normal, low, high):
    """Bound n.e for the entire closed interval in beta, including either sign of n_z."""
    x, _, z = normal
    return max((z * (1 - a*b) + x * (a + b)) / (1 + a*b)
               for a, b in ((low, low), (low, high), (high, high)))


def witness_table(low, high):
    """Retain one valid threshold per normal; validity is checked at that threshold."""
    forms = []
    for n in product(range(-SHELL, SHELL + 1), repeat=3):
        if max(map(abs, n)) != SHELL:
            continue
        z = n[2]
        norm_squared = sum(x*x for x in n)
        bound = upper_dot(n, low, high)
        for i in range(abs(z)*TICKS + 1):
            t = F(i, TICKS)
            delta = norm_squared - t*t
            if delta <= 0:
                continue
            if z >= t:
                padding = 0
            elif -z > t:
                padding = CLEAN_CAP * delta / (-z - t)
            else:
                continue
            minus_trace = 15*t - 5*bound - 6*padding
            minus_second = 125*t - 75*bound - 36*padding
            cost = DET_G * (delta + 2*t*padding)
            if min(minus_trace, minus_second) > 0 and minus_trace*minus_second > cost:
                forms.append((tuple(TICKS*x for x in n), i))
                break
    return forms


def admits(normal, threshold, face, side, corners):
    """A common sign at the four corners makes |n.A| >= t valid on the full patch."""
    if threshold == 0:
        return True
    base = normal[face]*side
    a, b = normal[(face+1) % 3], normal[(face+2) % 3]
    first_x, first_y, _ = corners[0]
    sign = 1 if base + a*first_x + b*first_y > 0 else -1
    for x, y, squared_norm in corners:
        dot = sign*(base + a*x + b*y)
        if dot <= 0 or dot*dot < threshold*threshold*squared_norm:
            return False
    return True


def cover(low, high):
    forms = witness_table(low, high)

    @lru_cache(maxsize=None)
    def mask(patch):
        face, depth, i, j = patch
        side = 1 << depth
        corners = []
        for u, v in product((0, 2), repeat=2):
            x, y = 2*i - side + u, 2*j - side + v
            corners.append((x, y, side*side + x*x + y*y))
        result = 0
        for index, (n, t) in enumerate(forms):
            if admits(n, t, face, side, corners):
                result |= 1 << index
        return result

    stack = list(combinations_with_replacement(((f, 0, 0, 0) for f in range(3)), 2))
    totals = [0, 0]
    deepest = 0
    while stack:
        a, b = stack.pop()
        common = mask(a) & mask(b)
        if common:
            index = (common & -common).bit_length() - 1
            padded = forms[index][0][2] < 0
            totals[int(padded)] += 1
            deepest = max(deepest, a[1] + b[1])
            continue
        if a[1] > b[1]:
            a, b = b, a
        face, depth, i, j = a
        if depth >= 9:
            raise ArithmeticError(f'uncovered pair at beta in [{low}, {high}]: {a}, {b}')
        for u, v in product((0, 1), repeat=2):
            stack.append((b, (face, depth+1, 2*i+u, 2*j+v)))
    mask.cache_clear()
    print(f'PASS beta in [{low}, {high}]: {sum(totals)} closed axis pairs '
          f'({totals[1]} padded), max combined depth {deepest}.', flush=True)
    return sum(totals)


def main():
    if F(6**3, DET_G) != F(18, 25) or CLEAN_CAP != F(1, 4) / F(18, 25):
        raise ArithmeticError('clean slope cap normalization')
    if CUTS[0] != 0 or any(a >= b for a, b in zip(CUTS, CUTS[1:])):
        raise ArithmeticError('tilt cuts must increase from zero')
    total = sum(cover(a, b) for a, b in zip(CUTS, CUTS[1:]))
    # For p=cut..1/2 use the horizontal normal. For p>=1/2 use n=-e.
    cut = CUTS[-1]**2 / (1+CUTS[-1]**2)
    horizontal = 4*5*75*cut*(1-cut)
    if cut != F(4, 13) or not (0 <= cut <= F(1, 2) and horizontal > DET_G and 5*75 > DET_G):
        raise ArithmeticError('analytic high-tilt bounds or join')
    print(f'PASS {cut} <= p <= 1/2: horizontal trace product >= {horizontal} > {DET_G}.')
    print(f'PASS 1/2 <= p <= 1: opposite-eigenray trace product 375 > {DET_G}.')
    print(f'PASS full 0 <= p <= 1 with repeated eigenvalue 6/21; {total} closed axis pairs.')


if __name__ == '__main__':
    main()
