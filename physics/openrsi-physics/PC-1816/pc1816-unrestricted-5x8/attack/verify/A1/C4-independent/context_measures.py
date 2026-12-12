#!/usr/bin/env python3
"""Context only (NUMERICAL, not part of the claim): the C4 percentages are for the uniform
(Lebesgue) measure on the triangle 0 <= s3/s1 <= s2/s1 <= 1.  Here the same three exclusion
sets are measured under the unitarily invariant (Haar) measure on two-qutrit pure states
(Schmidt amplitudes = singular values of a normalized complex Gaussian 3x3 matrix), to show
that the fractions are parametrization dependent.  Plain MC, fixed seed, Philox generator.
"""
import json
import os
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))


def main(n=400_000, seed=7):
    rng = np.random.Generator(np.random.Philox(seed))
    Z = rng.normal(size=(n, 3, 3)) + 1j * rng.normal(size=(n, 3, 3))
    s = np.linalg.svd(Z, compute_uv=False)          # sorted descending
    s = s / s[:, [0]]
    L = s[:, 0] > 2 * s[:, 1]
    I = s[:, 0] >= s[:, 1] + s[:, 2]
    out = {'n': n, 'seed': seed, 'measure': 'Haar pure two-qutrit states',
           'L': float(L.mean()), 'I': float(I.mean()), 'L_minus_I': float((L & ~I).mean())}
    for m in (13, 15):
        II = s[:, 0] > 2 * m * s[:, 2]
        out['II_m%d' % m] = float(II.mean())
        out['II_minus_I_m%d' % m] = float((II & ~I).mean())
    print(json.dumps(out, indent=1))
    os.makedirs(os.path.join(HERE, 'results'), exist_ok=True)
    json.dump(out, open(os.path.join(HERE, 'results', 'context_measures.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
