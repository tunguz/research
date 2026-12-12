"""Independent coverage check for all auxiliary predicates in the five archives."""

from collections import Counter
from functools import lru_cache, reduce
import gzip, json
from itertools import product
from operator import and_, or_
from pathlib import Path

HERE = Path(__file__).resolve().parent


@lru_cache(None)
def table(sizes):
    # One bit per Alice word. Columns are masks on her global answer indices.
    groups = [range(sum(sizes[:j]), sum(sizes[: j + 1])) for j in range(len(sizes))]
    words = [sum(1 << k for k in seq) for seq in product(*groups)]

    @lru_cache(None)
    def hit(column):
        return sum(1 << j for j, w in enumerate(words) if w & column)

    return (1 << len(words)) - 1, hit


def verify():
    seen = set()
    tally = Counter()
    tested = 0
    for folder in ["alice", "bob", "four", "mixed", "mixedlight"]:
        archive = "loss.json.gz" if folder == "four" else "loss.jsonl.gz"
        with gzip.open(HERE / folder / archive, "rt") as f:
            for line in f:
                (sizes, groups), kind, _, _ = json.loads(line)
                tally[kind] += 1
                sizes = tuple(sizes)
                key = sizes, tuple(map(tuple, groups))
                if key in seen:
                    continue
                seen.add(key)
                required, hit = table(sizes)
                blocked = reduce(or_, (reduce(and_, map(hit, g)) for g in groups))
                if blocked != required:
                    raise ValueError(("unblocked word", key))
                tested += required.bit_length()
    if (len(seen), tested) != (59511, 15576813) or tally != Counter(
        conditional=37493, joint=19920, consistent=2109
    ):
        raise ValueError((len(seen), tested, tally))
    print(
        "PASS", len(seen), "distinct keys,", tested, "Alice words blocked", flush=True
    )


if __name__ == "__main__":
    verify()
