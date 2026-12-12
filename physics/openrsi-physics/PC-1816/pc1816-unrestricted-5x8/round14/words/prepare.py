#!/usr/bin/env python3
"""Pack discovered Hermitian directions into a reproducible two-resolution chart bank."""
import argparse
from collections import defaultdict
import gzip
from itertools import product
import json
from pathlib import Path

import numpy as np


def records(path):
    with path.open() as source:
        for line in source:
            sign, pos, active, other = json.loads(line)
            yield (sign, tuple(pos)), (
                list(map(tuple, active)),
                list(map(tuple, other)),
            )


def normalized(values):
    h = np.array(values, dtype=float)
    h[..., :3] -= h[..., :3].mean(axis=-1, keepdims=True)
    return h / (np.linalg.norm(h, axis=-1, keepdims=True) + 1e-15)


def select(active, other, maximum):
    chosen = list(dict.fromkeys(active))
    candidates = list(dict.fromkeys(other))
    if len(chosen) < maximum and candidates:
        trial = normalized(candidates)
        dist = (
            np.max(trial @ normalized(chosen).T, axis=1)
            if chosen
            else np.zeros(len(trial))
        )
        while len(chosen) < maximum:
            i = int(dist.argmin())
            if dist[i] > 0.997:
                break
            chosen.append(candidates[i])
            dist[i] = 2
            dist = np.maximum(dist, trial @ trial[i])
    return chosen[:maximum]


def sibling_keys(sign, pos):
    for i in range(4):
        q = list(pos)
        q[i] += 1 if pos[i] % 2 == 0 else -1
        yield sign, tuple(q)


def make(path4, path8, path16, destination):
    levels = [dict(records(path)) for path in (path4, path8, path16)]
    coarse, medium, fine = levels
    refined = {(s, tuple(v // 2 for v in p)) for s, p in fine}
    bank = {}
    tiles = []
    for (s, p), (act, other) in sorted(medium.items()):
        parent = s, tuple(v // 2 for v in p)
        base = act + coarse[parent][0]
        for key in sibling_keys(s, p):
            base += medium[key][0]
        base = select(base, other, 28)
        region = (s, p)
        if region in refined:
            children = [
                (16, tuple(2 * i + bit for i, bit in zip(p, bits)))
                for bits in product((0, 1), repeat=4)
            ]
        else:
            children = [(12, p)]
        for depth, q in children:
            extras, axes = [], []
            if (s, q) in fine and depth == 16:
                active, pool = fine[s, q]
                extras = list(active)
                for key in sibling_keys(s, q):
                    extras += fine.get(key, ([], []))[0]
                axes = select(extras, pool, 24)
            unique = list(dict.fromkeys(axes + base))
            ids = [bank.setdefault(h, len(bank)) for h in unique]
            tiles.append((s, depth, *q, len(ids), *ids))
    with destination.open("wb") as raw, gzip.GzipFile(
        fileobj=raw, mode="wb", mtime=0, filename=""
    ) as out:

        def line(values):
            out.write((" ".join(map(str, values)) + "\n").encode("ascii"))

        line(("H51WORDS1", len(bank), len(tiles)))
        for h in bank:
            line(h)
        for tile in tiles:
            line(tile)
    print(f"Saved {len(bank)} directions across {len(tiles)} disjoint tiles.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("mesh4", "mesh8", "fine16", "destination"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    make(args.mesh4, args.mesh8, args.fine16, args.destination)
