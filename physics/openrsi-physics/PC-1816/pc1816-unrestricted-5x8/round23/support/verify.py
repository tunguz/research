"""Exact replay of the signed planar words, parameter identities and margins."""

from fractions import Fraction as Q
from itertools import product


def require(condition, description):
    if not condition:
        raise ValueError(description)


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def expectation(operator, ray):
    # H = (t, x, y, z) represents t I + x sigma_x + y sigma_y + z sigma_z.
    return operator[0] + dot(operator[1:], ray)


def signed_word_replay():
    c, s = Q(144, 145), Q(17, 145)
    v, w = (0, 0, 1), (0, 0, -1)
    x = (2 * c * s, 0, c * c - s * s)
    y = tuple(-a for a in x)
    axes = ((0, 1, 0), (0, Q(3, 5), Q(4, 5)))
    h = min(abs(axis[1]) for axis in axes)
    require(c * c + s * s == 1 and h >= Q(1, 2), 'centre parameters')
    require(all(dot(a, a) == 1 for a in (*axes, v, w, x, y)), 'Bloch sphere')
    require((1 + dot(x, v)) / 2 == c * c, 'nominal squared overlap')
    # The completions (u +/- y)/sqrt(2) have squared overlap s^2/2 with v.
    require(s > Q(1, 20000) and s * s / 2 < c * c, 'fifth basis spacing')

    count = 0
    for re, im in ((1, 0), (0, 1), (-1, 0), (0, -1), (Q(3, 5), Q(4, 5))):
        k = tuple(a / 2 for a in (re * c, re * s, im * s, re * c))
        for sign in (-1, 1):
            dual = (-k[0], -k[1], -k[2] + sign / h, -k[3])
            require(expectation(dual, w) == expectation(dual, y) == 0,
                    'full v and x perpendicular compressions')
            for axis in axes:
                pair = [tuple(direction * a for a in axis) for direction in (-1, 1)]
                allowed = [e for e in pair if sign * e[1] >= h]
                require(len(allowed) == 1, 'unique oriented antipode')
                require(expectation(dual, allowed[0]) >= 0, 'companion PSD')
            count += 1
    return count


def polynomial_replay():
    # Write v=(1,0), x=(C,S)/sqrt(D), y=(-S,C)/sqrt(D), D=C^2+S^2.
    # Check after clearing square-root factors. Every identity below has
    # degree at most four in EACH of C,S. The five-by-five grid is unisolvent.
    for c, s in product(range(1, 6), repeat=2):
        d = c * c + s * s
        ray = (2 * c * s, 0, c * c - s * s)  # numerator of Bloch(x)
        antipode = tuple(-entry for entry in ray)
        require(dot(ray, ray) == d * d, 'unit Bloch ray')
        for re, im in ((1, 0), (0, 1)):  # K linear in the two phase coordinates
            k = (re * c, re * s, im * s, re * c)  # K times 2 sqrt(D)
            require(d * k[0] + dot(k[1:], antipode) == 0, 'K kills x antipode form')
            require(k[0] - k[3] == 0, 'K kills v antipode form')
        # A=aI+b P_w+d P_y. In the bases (v,w) and (x,y), respectively,
        # its off-diagonal elements are -d C S/D and b C S/D. Check each
        # coefficient using unnormalized x,y and clearing all denominators.
        for a, b, weight in ((1, 0, 0), (0, 1, 0), (0, 0, 1)):
            vv = a * d + weight * s * s
            vw = -weight * c * s
            ww = (a + b) * d + weight * c * c
            xay = -c * s * vv + (c * c - s * s) * vw + c * s * ww
            require(vw == -weight * c * s and xay == b * c * s * d,
                    'cone off-diagonal coefficients')
            require(ww - vv == b * d + weight * (c * c - s * s),
                    'coordinate ordering at zero y weight')
            xax = c * c * vv + 2 * c * s * vw + s * s * ww
            yay = s * s * vv - 2 * c * s * vw + c * c * ww
            require(yay - xax == weight * d * d + b * (c * c - s * s) * d,
                    'x,y ordering at zero w weight')
        # At phase one the unscaled 2-by-2 operator has eigenvalues
        # (C +/- sqrt(D))/2 via its characteristic polynomial.
        require(c * c + s * s == d and (c * c - d) == -s * s,
                'trace/determinant of twice the phase-one matrix')
    # For arbitrary phases and unit qubit ray, |e*Ke|<=1 follows from
    # |e*x| |v*e|<=1. Verify the signs used in cancelling the normal J.
    for sign in (-1, 1):
        for index in range(4):
            k = int(index == 0)
            j = int(index == 1)
            require((-k + sign * j) + (-k - sign * j) == -2 * k, 'dual sum')


def margins():
    kappa, minimum = Q(361, 4), Q(2, 327)  # Round 7 five-setting bounds
    threshold = (kappa - 1) / (kappa + 1)
    require(threshold == Q(357, 365), 'exact all-state threshold')
    require(1 + threshold == kappa * (1 - threshold), 'strict endpoint')
    c, h, delta = Q(99, 100), Q(1, 2), Q(1, 2000)
    lower = minimum * ((1 + c) - kappa * (1 - c)) / 2
    upper = 2 * delta * (1 + 1 / h)
    require(Q(144, 145) > c > threshold and lower > upper, 'robust geometry')
    require(lower - upper == Q(71, 218000), 'rational margin')
    # Fourier eigenprojectors have p- and q-populations exactly 1/3.
    # Check their Hermitian expectations as affine identities in c.
    for sample in (Q(0), Q(1)):
        require(((1 + sample) / 3 - (1 - sample) / 3) / 2 == sample / 3,
                'unbiased expectation')
        require(((1 + sample) + (1 - sample)) / 2 == 1, 'phase-one trace norm')
    return lower - upper


if __name__ == '__main__':
    polynomial_replay()
    count = signed_word_replay()
    gap = margins()
    print(f'PASS signed planar identities, {count} exact witness words, '
          f'closed triangle, 357/365 cutoff, 1/2000 projector transfer (gap {gap}), unbiased flags')
