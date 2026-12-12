"""Find the minimum question product when both parties use bases of the 57 rays."""

from itertools import combinations, product
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "search"))
from e57_search import bases_of, e57
from cover import popcount


def cover(clauses, budget):
    """Pick Bob basis indices so that each word is excluded somewhere."""
    if not clauses:
        return []
    if not budget:
        return None
    first = min(clauses, key=popcount)
    while first:
        bit = first & -first
        first -= bit
        remaining = [mask for mask in clauses if not (mask & bit)]
        solution = cover(remaining, budget - 1)
        if solution is not None:
            return [bit.bit_length() - 1] + solution
    return None


def word_clauses(settings, allowed, count):
    """Mask bit y is set if no output of Bob's basis y survives this word."""
    all_bases = (1 << count) - 1
    clauses = set()
    for word in product(*settings):
        compatible = allowed[word[0]]
        for ray in word[1:]:
            compatible &= allowed[ray]
        survives = compatible | (compatible >> count) | (compatible >> (2 * count))
        excluded = all_bases & ~survives
        if not excluded:
            return None
        clauses.add(excluded)
    return clauses


def main():
    rays = e57()
    orthogonal, bases = bases_of(rays)
    count = len(bases)
    assert (len(rays), count) == (57, 22)
    allowed = [
        sum(1 << (b * count + y) for y, basis in enumerate(bases)
            for b, other in enumerate(basis) if not orthogonal[ray][other])
        for ray in range(len(rays))
    ]
    reports = []
    # The smaller side has at most six inputs at product <= 44.
    # Repeated settings are redundant. Smaller distinct sets can be padded.
    for alice_size, bob_budget in [(1, 22), (2, 22), (3, 14), (4, 11), (5, 8), (6, 7), (5, 9)]:
        tried = 0
        witness = None
        for idx in combinations(range(count), alice_size):
            tried += 1
            clauses = word_clauses([bases[x] for x in idx], allowed, count)
            if clauses is None:
                continue
            bob = cover(clauses, bob_budget)
            if bob is not None:
                witness = {"alice": idx, "bob": bob}
                break
        reports.append({"shape": [alice_size, bob_budget], "subsets_checked": tried,
                        "first_cover": witness})
    assert all(row["first_cover"] is None for row in reports[:-1])
    assert len(reports[-1]["first_cover"]["bob"]) == 9
    print(json.dumps({"rays": len(rays), "bases": count, "cases": reports,
                      "minimum_product_in_library": 45}, indent=2))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run Python with assertions enabled.")
    main()
