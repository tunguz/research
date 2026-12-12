"""Verify dimension-independent loss bounds on the minimal weakened predicates."""

from collections import Counter
from fractions import Fraction
import gzip
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parent / "cores/classes.json.gz"


def require(condition, why):
    if not condition:
        raise ValueError(why)


def read_games():
    with gzip.open(SOURCE, "rt") as source:
        archive = json.load(source)
    mandatory = [tuple(e) for e in archive["mandatory"]]
    optional = [tuple(e) for e in archive["optional"]]
    require(len(mandatory) == 26 and len(optional) == 40, "wrong core template")
    classes = archive["classes"]
    require(
        len(classes) == 5939
        and len({mask for mask, _ in classes}) == 5939
        and sum(count for _, count in classes) == 23705,
        "wrong class census",
    )
    for mask, multiplicity in classes:
        yield mask, multiplicity, mandatory + [z for k, z in enumerate(optional) if mask >> k & 1]


def coeffs(setting, outcome):
    j = 2 * setting + 1
    return (((j, 1),), ((j + 1, 1),), ((0, 1), (j, -1), (j + 1, -1)))[outcome]


def add_form(matrix, u, v, weight):
    for i, a in u:
        for j, b in v:
            matrix[i][j] += a * b * weight
            matrix[j][i] += a * b * weight


def positive(matrix):
    """Check leading principal minors by fraction-free symmetric elimination."""
    previous = 1
    for k in range(len(matrix)):
        pivot = matrix[k][k]
        if pivot <= 0:
            return False
        for i in range(k + 1, len(matrix)):
            link = matrix[k][i]
            for j in range(i, len(matrix)):
                matrix[i][j] = (pivot * matrix[i][j] - link * matrix[k][j]) // previous
        previous = pivot
    return True


def blocks(zeros, side, den, shift, norm, common, orth):
    if side == "A":
        n, m = 5, 6
    elif side == "B":
        n, m = 6, 5
        zeros = [(j, b, i, a) for i, a, j, b in zeros]
    else:
        raise ValueError("unknown block party")
    size = 2 * n + 1
    triangle = [(i, k) for i in range(size) for k in range(i, size)]
    require(
        len(common) == m - 1 and all(len(row) == len(triangle) for row in common),
        "incomplete consistency dual",
    )
    require(
        len(orth) == 3 * m and all(len(row) == 3 * n for row in orth),
        "incomplete orthogonality dual",
    )
    require(all(type(v) is int for row in common + orth for v in row), "nonintegral dual")
    totals = [-sum(row[h] for row in common) for h in range(len(triangle))]
    totals[0] += norm
    for j, weights in enumerate([totals] + common):
        anchor = [[0] * size for _ in range(size)]
        for (u, v), value in zip(triangle, weights):
            anchor[u][v] = anchor[v][u] = 2 * value
        for i in range(size):
            anchor[i][i] += 2 * shift
        for b in range(3):
            matrix = [row[:] for row in anchor]
            for i in range(n):
                for k, (a, c) in enumerate(((1, 0), (2, 0), (2, 1))):
                    add_form(matrix, coeffs(i, a), coeffs(i, c), orth[3 * j + b][3 * i + k])
            for i, a, k, c in zeros:
                if k == j and c == b:
                    add_form(matrix, coeffs(i, a), ((0, 1),), den)
            yield matrix


def check(zeros, cert):
    party, den, shift, norm, common, orth = cert
    require(
        type(den) is int and den > 0 and type(shift) is int and shift >= 0 and type(norm) is int,
        "invalid scales",
    )
    trace_cap = {"A": 36, "B": 35}[party]
    floor = Fraction(-norm - trace_cap * shift, den)
    require(floor > 0, "nonpositive loss bound")
    for matrix in blocks(zeros, party, den, shift, norm, common, orth):
        require(positive(matrix), "nonpositive certificate block")
    return floor


def main():
    with gzip.open(HERE / "certificates.json.gz", "rt") as file:
        records = json.load(file)
    summary = Counter()
    worst = None
    for key, mult, zeros in read_games():
        cert = records.pop(str(key))
        require(cert is not None, "missing quantum exclusion certificate")
        floor = check(zeros, cert)
        summary["certified_classes"] += 1
        summary["certified_cores"] += mult
        summary[f"{cert[0]}_certificates"] += 1
        summary["positive_definite_blocks"] += {"A": 18, "B": 15}[cert[0]]
        worst = min(worst, floor) if worst is not None else floor
    require(not records, "foreign certificate")
    summary["uniform_total_loss_bound"] = str(worst)
    require(dict(summary) == json.loads((HERE / "results.json").read_text()), "incorrect results")
    print("Conditional quantum exclusions:", dict(summary))


if __name__ == "__main__":
    main()
