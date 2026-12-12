"""Pack the selected Hermitian directions and their disjoint dyadic tiles."""

import argparse
import gzip
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("proposals", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    with gzip.open(HERE.parent / "words/directions.txt.gz", "rt") as f:
        _, n, _ = f.readline().split()
        normals = [tuple(map(int, f.readline().split())) for _ in range(int(n))]
        old = {}
        for line in f:
            s, d, a, b, c, e, k, *ids = map(int, line.split())
            old[s, d, (a, b, c, e)] = [normals[i] for i in ids]
    tiles = {}
    for row in args.proposals.open():
        sign, pos, forms = json.loads(row)
        pos = tuple(pos)
        previous = old.get((sign, 16, pos), old.get((sign, 12, tuple(i // 2 for i in pos)), []))
        new = list(dict.fromkeys(map(tuple, forms)))
        extra = [h for h in new if h not in previous]
        if extra:
            tiles[sign, pos] = list(dict.fromkeys(previous[:12] + extra + previous[12:]))[:64]
    ids = {}
    for key, bank in sorted(tiles.items()):
        for h in bank:
            if h not in ids:
                ids[h] = len(ids)
    with args.output.open("wb") as f, gzip.GzipFile(
        filename="", mode="wb", fileobj=f, mtime=0
    ) as z:

        def write(vals):
            z.write((" ".join(map(str, vals)) + "\n").encode())

        write(("H51WORDS1", len(ids), len(tiles)))
        for h in ids:
            write(h)
        for (sign, pos), bank in sorted(tiles.items()):
            write((sign, 16, *pos, len(bank), *(ids[h] for h in bank)))
    print(f"{len(tiles)} tiles, {len(ids)} directions")


if __name__ == "__main__":
    main()
