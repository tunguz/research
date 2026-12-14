"""Reproduce the interval grids between the ninth-flow and low-volume covers."""

from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from itertools import product
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

import ninth_flow
import ten_band
import volume_cut
from middle_flow import compile_cpp

LABELS = ("tilt", "turn", "axis", "jet", "lower", "corner", "last", "floor")
TILTED = (0, 1, 4, 6)
AXIS = (2, 5)
SCALAR = (3, 7)
PARENT = {
    "deep": "88d0e9b73952ba0bc8718373ca8651757bd340eb41f1e0c07d2b4ce1c7968be2",
    "deepjet": "e55d009c46a8c4fe9bd0ce2b11281c07c5152126319da1e0bfa3ccf4f724f7df",
    "bridge": "28e09dd9b5c292e5fe0a17936b5cc2e7f1e3d8a119901d0c4c0964580e7093cb",
}


def tiles():
    for n, j in product(range(462, 475), range(103, 108)):
        yield 0 if n < 472 else 1, 1, j, n
    for a, i, j in product(range(1, 22), range(1, 9), range(5)):
        yield 2, a, i, j
    for j in range(16):
        yield 3, 1, j
    for n, j in product(range(472, 480), range(101, 105)):
        yield 4 if n < 476 else 6, 1, j, n
    for a, i, j in product(range(8, 22), range(1, 3), range(3)):
        yield 5, a, i, j
    for j in range(16):
        yield 7, 1, j


def source(i):
    if i in AXIS:
        name = "bridge"
        s = ten_band.source(name)
    else:
        name = "deepjet" if i in SCALAR else "deep"
        s = ninth_flow.source(ninth_flow.LABELS.index(name))
    if sha256(s.encode()).hexdigest() != PARENT[name]:
        raise ValueError(f"Changed parent {name}")

    def sub(old, new):
        nonlocal s
        if s.count(old) != 1:
            raise ValueError(old)
        s = s.replace(old, new)

    if i == 2:
        sub("K.lo()>.01659 || K.hi()<.01453", "K.lo()>.02162 || K.hi()<.01284")
        sub(
            "(G*G*P).lo()>.0032 || (G*G*P).hi()<.00185",
            "(G*G*P).lo()>.00335 || (G*G*P).hi()<.00157",
        )
        sub("double l=.4638671875,r=.46875;", "double l=.451171875,r=.47265625;")
        sub(
            "t.lo()>.0625 || t.hi()<.0065 || (4*P-2*l*(1-l)).hi()<0",
            "t.lo()>.03 || t.hi()<.015625 || (9*P).hi()<2 || (P.hi()<1 && r.hi()<.4638671875)",
        )
        sub("(V-10*z).lo()>0 ||", "(V-10*z).hi()<0 ||")
    elif i == 5:
        sub("K.lo()>.01659 || K.hi()<.01453", "K.lo()>.01780 || K.hi()<.01453")
        sub(
            "(G*G*P).lo()>.0032 || (G*G*P).hi()<.00185",
            "(G*G*P).lo()>.00171 || (G*G*P).hi()<.00080",
        )
        sub("double l=.4638671875,r=.46875;", "double l=.4609375,r=.46875;")
        sub(
            "t.lo()>.0625 || t.hi()<.0065 || (4*P-2*l*(1-l)).hi()<0",
            "t.lo()>.015625 || t.hi()<.0078125 || P.hi()<1",
        )
        sub("(V-10*z).lo()>0 ||", "(V-10*z).hi()<0 ||")
    elif i in SCALAR:
        sub(
            "I(462.)/1024, l=I(449.)/1024",
            "I(472.)/1024, l=I(462.)/1024"
            if i == 3
            else "I(476.)/1024, l=I(472.)/1024",
        )
        if i == 7:
            sub("t.lo()>0.015625", "t.lo()>0.0078125")
        sub("P.x > 2.5", "P.x > 1.25")
        sub("I((n + .5) / 16, 1. / 32)", "I((n+.5)/32,1./64)")
    elif i in TILTED:
        sub("n < 449 || n >= 462", "n < 462 || n >= 484")
        sub("I v((j-100+.5)/128,1./256);", "I v((j-100+.5)/256,1./512);")
        sub("i = 6; i < 24;", "i = 11; i < 24;")
        sub(
            "t.hi()<.015625 || t.lo()>.046875",
            "t.hi()<.0078125 || t.lo()>.015625"
            if i in (4, 6)
            else "t.hi()<.015625 || t.lo()>.03125",
        )
        if i == 6:
            sub("(V-10*z).hi()<0", "(V-10*z).hi()<0 || (V-11*z).lo()>0")
            sub("++restarts > 400000", "++restarts > 750000")
        sub(
            "else if(c.d.hi()<.4999999)",
            """else if(c.d.lo()>.57000001&&c.d.hi()<.61999999){Mx=.209999;Px=.429999;Ex=.624999;Rx=1.099999;K=.88;C=.76;A0=1.54;Ac=.83;Ar=.40;upw=.90;lw=.22;}
    else if(c.d.hi()<.4999999)""",
        )
        if i != 0:
            sub(
                "else if(c.d.hi()<.4999999)",
                """else if(c.d.lo()>.61000001&&c.d.hi()<.64999999){Mx=.159999;Px=.329999;Ex=.562499;Rx=1.099999;K=.87;C=.72;A0=1.43;Ac=.77;Ar=.42;upw=.85;lw=.19;}
    else if(c.d.hi()<.4999999)""",
            )
    else:
        raise ValueError(i)
    return s


def record(key, output):
    i, *args = key
    case = 5 if i in AXIS else 3 if i in SCALAR else 0
    row = volume_cut.record((case, *args), output)
    return " ".join([str(i), *row.split()[1:]])


def audit(lines, parts=range(len(LABELS))):
    expected = {k for k in tiles() if k[0] in parts}
    total = {i: Counter() for i in parts}
    depths = {i: 0 for i in parts}
    for row in lines:
        data = tuple(map(int, row.split()))
        key = data[:-7]
        if key not in expected or min(data[-7:]) < 0:
            raise ValueError(row)
        expected.remove(key)
        i = key[0]
        cells, germs, steps, good, drops, cuts, depth = data[-7:]
        roots = 13 if i in TILTED else 1
        if (
            cells < roots
            or cells != 2 * (good + drops + cuts) - roots
            or not good + drops <= germs <= cells - cuts
            or i in SCALAR
            and good != 0
            or i in TILTED
            and cells != germs + cuts
            or depth > (57 if i in SCALAR else 55 if i in AXIS else 61)
        ):
            raise ValueError(row)
        depths[i] = max(depths[i], depth)
        total[i].update(
            tiles=1,
            cells=cells,
            attempts=germs,
            steps=steps,
            transverse=good,
            excluded=drops,
            cuts=cuts,
        )
    if expected:
        raise ValueError(f"Missing {len(expected)} tiles")
    for i, counts in total.items():
        print("PASS", LABELS[i], dict(counts), "depth", depths[i])
    print("Total", dict(sum(total.values(), Counter())))


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    p = ArgumentParser(description=__doc__)
    p.add_argument("--jobs", type=int, default=8)
    p.add_argument("--part", choices=LABELS)
    mode = p.add_mutually_exclusive_group()
    mode.add_argument("--source", type=Path)
    mode.add_argument("--record", type=Path)
    mode.add_argument("--audit", type=Path)
    args = p.parse_args()
    parts = [LABELS.index(args.part)] if args.part else range(len(LABELS))
    if args.audit:
        print("Tile counts only, no integrations")
        audit(args.audit.read_text().splitlines(), parts)
        return
    with TemporaryDirectory(prefix="pc3461-eleventh-") as d:
        root = Path(d)
        if args.source:
            args.source.mkdir()
        for i in parts:
            src = (args.source or root) / (LABELS[i] + ".cpp")
            src.write_text(source(i))
            if not args.source:
                compile_cpp(src, root / LABELS[i])
        if args.source:
            return

        def check(key):
            binary = root / LABELS[key[0]]
            proc = run([binary, *map(str, key[1:])], text=True, stdout=-1)
            if proc.returncode:
                raise RuntimeError(f"Failed {key}\n{proc.stdout}")
            return record(key, proc.stdout)

        keys = [key for key in tiles() if key[0] in parts]

        # Start the costly scalar and near-double-end rows early.
        order = sorted(keys, key=lambda k: k[0] in AXIS)
        with ThreadPoolExecutor(args.jobs) as pool:
            outputs = dict(zip(order, pool.map(check, order)))
        lines = [outputs[k] for k in keys]
        audit(lines, parts)
        if args.record:
            with args.record.open("x") as f:
                f.write("\n".join(lines) + "\n")


if __name__ == "__main__":
    main()
