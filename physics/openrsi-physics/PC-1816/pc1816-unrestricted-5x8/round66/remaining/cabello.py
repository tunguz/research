"""Test four-input restrictions of the exact Cabello control."""

from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
import importlib.util
from itertools import combinations, product
from pathlib import Path

if not __debug__:
    raise RuntimeError("Enable assertion checks")
spec = importlib.util.spec_from_file_location(
    "controls43", Path(__file__).resolve().parent / "../../round43/controls/verify.py"
)
controls = importlib.util.module_from_spec(spec)
spec.loader.exec_module(controls)


@lru_cache(None)
def squared_overlap(a, b):
    return Q(controls.abs2(controls.inner(a, b)), controls.norm(a)*controls.norm(b))


def linear_solve(matrix):
    """Solve M c = 1 exactly, ignoring dependent faces."""
    n = len(matrix)
    rows = [list(r)+[Q(1)] for r in matrix]
    for i in range(n):
        if not rows[i][i]:
            return None  # Gram matrix, so every independent principal block is PD
        rows[i] = [x/rows[i][i] for x in rows[i]]
        for j in range(n):
            if j != i:
                r = rows[j][i]
                rows[j] = [x-r*y for x, y in zip(rows[j], rows[i])]
    return [r[-1] for r in rows]


@lru_cache(None)
def minimum_purity(gram):
    n = len(gram)
    for k in range(1, n+1):
        for face in combinations(range(n), k):
            c = linear_solve([[gram[i][j] for j in face] for i in face])
            if c is None or min(c) <= 0:
                continue
            if all(sum(gram[i][j]*x for j, x in zip(face, c)) >= 1
                   for i in range(n)):
                return Q(1, sum(c))
    raise ArithmeticError("missing minimizing face")


def classify(word):
    return minimum_purity(tuple(tuple(squared_overlap(a, b) for b in word)
                                for a in word))


def hits(alice, bob):
    return not squared_overlap(alice, bob)


def main():
    alice, bob = controls.cabello()
    mask, g = controls.check_decompositions(alice, bob)
    controls.verify_cabello(mask, alice, bob, g)
    A, B = ([[r for _, r in basis] for basis in side] for side in (alice, bob))
    # The slots hit by each answer span its orthogonal plane. Thus a
    # replacement preserving the hits must be on that exact line.
    for basis in A:
        for a in basis:
            killed = [b for group in B for b in group if hits(a, b)]
            assert any(squared_overlap(b, c) < 1 for b, c in combinations(killed, 2))
    for s, t in combinations(A, 2):
        assert all(squared_overlap(a, b) < 1 for a, b in product(s, t))
    print("PASS all ten pairs have zero replacement spaces")
    for i in range(5):
        free = A[:i] + A[i+1:]
        spectrum, counts = Counter(), Counter()
        for w in product(*free):
            pur = classify(w)
            spectrum[pur] += 1
            if pur <= Q(1, 2):
                continue
            survivors = [[b for b in basis if not any(hits(a, b) for a in w)]
                         for basis in B]
            assert all(survivors)
            masks = [frozenset(j for j, p in enumerate(A[i])
                               if all(hits(p, b) for b in slots)) for slots in survivors]
            assert set().union(*masks) == {0, 1, 2}
            useful = [slots for slots, m in zip(survivors, masks) if m]
            assert len(useful) >= 2
            if len(useful) == 2:
                # With G = I/3 the two survivor spans must be orthogonal.
                assert all(hits(b, c) for b, c in product(*useful))
            counts[len(useful)] += 1
        if i == 0:
            assert spectrum == {Q(1, 3): 3, Q(11, 27): 24, Q(1, 2): 18, Q(11, 21): 36}
            assert counts == {2: 36}
        else:
            assert spectrum == {Q(2, 5): 9, Q(23, 47): 54, Q(7, 13): 18}
            assert counts == {4: 18}
        print(f"PASS omitted input {i}, words above 1/2 by useful Bob inputs {dict(counts)}")
    assert all(classify(w) <= Q(1, 2) for w in product(*A))
    print("PASS Cabello fingerprint, 405 four-input words and 243 full words")


if __name__ == "__main__":
    main()
