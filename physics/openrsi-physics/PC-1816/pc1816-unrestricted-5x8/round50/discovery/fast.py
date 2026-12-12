"""Numerical proposal engines for the two Round 44 dual formats.

These routines search for strict feasibility. Only the integer replay in
loss.py determines whether a candidate is returned.
"""

from functools import lru_cache
from pathlib import Path
import sys

import numpy as np
from scipy.optimize import minimize
from scipy.sparse import coo_matrix, csr_matrix, hstack

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "round44"))
import loss


def normalize(rows, columns, values, height, width):
    design = coo_matrix(
        (np.asarray(values, dtype=float), (rows, columns)), shape=(height, width)
    ).tocsr()
    scales = 1 / np.sqrt(np.maximum(1.0, design.power(2).sum(axis=0).A1))
    return design.multiply(scales).tocsr(), scales


@lru_cache(maxsize=16)
def joint_design(a, b):
    size, equalities, cross = loss.forms(a, b)
    rows, cols, vals = [], [], []
    for index, equation in enumerate(equalities + cross):
        for j, k, coefficient in equation:
            rows.extend((size * j + k, size * k + j))
            cols.extend((index, index))
            vals.extend((coefficient, coefficient))
    design, scales = normalize(
        rows, cols, vals, size**2, len(equalities) + len(cross)
    )
    return size, design, scales, len(equalities)


def joint(a, b, forbidden, steps=100):
    size, design, scales, count = joint_design(tuple(a), tuple(b))
    transpose = design.T
    target = np.eye(size) * 1.02
    # Combine the loss coefficient and the nonnegativity multiplier.
    # Each forbidden coefficient is free. The allowed coefficients and
    # the normalization multiplier are nonpositive.
    free = np.zeros(design.shape[1], dtype=bool)
    free[1:count] = True
    positions = list(forbidden)
    free[count + np.asarray(positions, dtype=int)] = True

    def objective(x):
        residual = (design @ x).reshape(size, size) - target
        eigenvalues, u = np.linalg.eigh(residual)
        negative = np.minimum(eigenvalues, 0.0)
        with np.errstate(all="ignore"):
            gradient = transpose @ (((u * negative) @ u.T).ravel())
        return 0.5 * np.sum(negative**2), gradient

    start = np.zeros(design.shape[1])
    start[0] = -1
    result = minimize(
        objective, start, jac=True, method="L-BFGS-B",
        bounds=[(None, None if f else 0) for f in free],
        options={"maxiter": steps, "gtol": 0.001, "maxcor": 12},
    )
    if not result.fun < 0.48:
        return
    for factor in (100, 10000):
        values = np.rint(result.x * scales * factor).astype(int)
        y = values[:count].tolist()
        y[0] = min(y[0], -1)
        denominator = int(max(1, max(values[count:])))
        z = -values[count:]
        z[positions] += denominator
        record = [denominator, y, z.tolist(), 0]
        try:
            bound = loss.verify(a, b, forbidden, record)
        except ValueError:
            continue
        return record, bound


@lru_cache(maxsize=16)
def conditional_design(a, b, side):
    _, other, _, size, pairs, triangle, _ = loss.conditional_layout(a, b, set(), side)
    rows, cols, vals = [], [], []
    variable = 0

    def put(block, i, j, coefficient):
        rows.append((block * size + i) * size + j)
        cols.append(variable)
        vals.append(coefficient)

    groups = loss.indices(other)
    for group in groups[1:]:
        for i, j in triangle:
            for current, sign in [(groups[0], -2), (group, 2)]:
                for block in current:
                    put(block, i, j, sign)
                    if i != j:
                        put(block, j, i, sign)
            variable += 1
    for block in range(sum(other)):
        for left, right in pairs:
            for i, x in left:
                for j, y in right:
                    put(block, i, j, x * y)
                    put(block, j, i, x * y)
            variable += 1
    return normalize(rows, cols, vals, sum(other) * size**2, variable)


def conditional(a, b, forbidden, side, steps=250):
    _, other, slots, size, pairs, triangle, zeros = loss.conditional_layout(
        a, b, forbidden, side
    )
    count = sum(other)
    fixed, scales = conditional_design(tuple(a), tuple(b), side)
    # The final column is the coefficient of the loss denominator.
    column = np.zeros((count, size, size))
    for index in zeros:
        i, block = divmod(index, count)
        for j, value in slots[i]:
            column[block, j, 0] += value
            column[block, 0, j] += value
    norm = np.linalg.norm(column)
    if not norm:
        return
    scale = 1 / norm
    design = hstack(
        [fixed, csr_matrix(column.ravel()[:, None] * scale)], format="csr"
    )
    transpose = design.T
    target = np.eye(size)[None, :, :] * 1.1

    def objective(x):
        residual = (design @ x).reshape(count, size, size) - target
        eigenvalues, u = np.linalg.eigh(residual)
        negative = np.minimum(eigenvalues, 0.0)
        gradient = np.einsum("bij,bkj->bik", u * negative[:, None, :], u)
        return 0.5 * np.sum(negative**2), transpose @ gradient.ravel()

    result = minimize(
        objective, np.zeros(design.shape[1]), jac=True, method="L-BFGS-B",
        options={"maxiter": steps, "gtol": 0.002, "maxcor": 12},
    )
    if not result.fun <= 0.5:
        return
    for factor in (100, 10000):
        values = np.rint(result.x[:-1] * scales * factor).astype(int)
        split = (len(other) - 1) * len(triangle)
        common = values[:split].reshape(len(other) - 1, len(triangle)).tolist()
        orth = values[split:].reshape(count, len(pairs)).tolist()
        denominator = int(round(result.x[-1] * scale * factor))
        record = [side, denominator, -1, common, orth, 0]
        try:
            bound = loss.verify_conditional(a, b, forbidden, record)
        except ValueError:
            continue
        return record, bound

