"""Reintegrate the two vertex charts and both exit sections in VERTEX_FLOW.md."""

from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from itertools import product
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from middle_flow import compile_cpp
import ratio_flow


def source(exit_face):
    filename = "vertex_exit.cpp" if exit_face else "vertex_entry.cpp"
    part = Path(__file__).with_name(filename).read_text()
    if not exit_face:
        return part
    s = ratio_flow.source(10)
    if (
        sha256(s.encode()).hexdigest()
        != "608a18e87909799beb4d566dd2361e412e2c34badb51e0a15722834749112cc7"
    ):
        raise ValueError("Changed physical solver")
    s = s[: s.index("bool slowCut(")]
    # Column 2 now represents v. Bound m independently throughout.
    old = "viaPressure(u,2,p,2)-(2-2*I(c.m.x))"
    assert s.count(old) == 2
    s = s.replace(old, "viaPressure(u,2,p)-c.L0")
    return s + part


def tiles():
    for j in range(-1, 16):
        yield (1, j)
    for w, first in enumerate((1578, 2598)):
        for j, i in product(range(first, first + 8), range(16)):
            yield 0, w, 24, j, i


def record(key, out):
    z = out.split()
    if z[::2] != "cells good excluded steps depth".split() or len(z) != 10:
        raise ValueError((key, out))
    return " ".join(map(str, (*key, *map(int, z[1::2]))))


def audit(rows):
    expected = set(tiles())
    stats = {}
    for row in rows:
        z = tuple(map(int, row.split()))
        key = z[:-5]
        if key not in expected or min(z[-5:]) < 0:
            raise ValueError(row)
        expected.remove(key)
        n, g, d, h, depth = z[-5:]
        face = key[0]
        if (
            n != 2 * (g + d) - 1
            or h < g + d
            or depth > (26 if face else 38)
            or (key == (1, -1) and g)
        ):
            raise ValueError(row)
        label = ("lower" if key[1] < 0 else "upper") if face else ("D", "P")[key[1]]
        counts = stats.setdefault(label, Counter())
        counts.update(tiles=1, nodes=n, transverse=g, excluded=d, steps=h)
        counts["depth"] = max(depth, counts["depth"])
    if expected:
        raise ValueError(f"Missing {len(expected)} tiles")
    for label, counts in stats.items():
        print("PASS", label, dict(counts))
    for face in (0, 1):
        print("Source", face, sha256(source(face).encode()).hexdigest())


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    p = ArgumentParser(description=__doc__)
    p.add_argument("--jobs", type=int, default=6)
    m = p.add_mutually_exclusive_group()
    m.add_argument("--record", type=Path)
    m.add_argument("--audit", type=Path)
    m.add_argument("--sample", type=Path)
    m.add_argument("--source", type=Path)
    opt = p.parse_args()
    if opt.audit:
        print("Saved counts only")
        audit(opt.audit.read_text().splitlines())
        return
    keys = list(tiles())
    if opt.sample:
        rows = opt.sample.read_text().splitlines()
        audit(rows)
        saved = {tuple(map(int, r.split()[:-5])): r for r in rows}
        keys = [(1, -1), (1, 2), (0, 0, 24, 1585, 15), (0, 1, 24, 2604, 10)]
    with TemporaryDirectory(prefix="pc3461-vertex-") as tmp:
        if opt.source:
            opt.source.mkdir()
        bins = []
        for i, label in enumerate(("entry", "exit")):
            path = (opt.source or Path(tmp)) / (label + ".cpp")
            path.write_text(source(i))
            bins.append(Path(tmp) / label)
            if not opt.source:
                compile_cpp(path, bins[i])
        if opt.source:
            return

        def check(key):
            proc = run(
                [bins[key[0]], *map(str, key[1:])], text=True, capture_output=True
            )
            if proc.returncode:
                raise RuntimeError((key, proc.stdout, proc.stderr))
            return record(key, proc.stdout)

        order = sorted(keys, key=lambda k: k[0] or k[3] not in (2604, 1585, 1584))
        with ThreadPoolExecutor(opt.jobs) as pool:
            answers = dict(zip(order, pool.map(check, order)))
        if opt.sample:
            for k in keys:
                if answers[k] != saved[k]:
                    raise ValueError(k)
                print("PASS sample", answers[k])
            return
        lines = [answers[k] for k in keys]
        audit(lines)
        if opt.record:
            with opt.record.open("x") as f:
                f.write("\n".join(lines) + "\n")


if __name__ == "__main__":
    main()
