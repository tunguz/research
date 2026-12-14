"""Generate and replay the closed interval grids of NINTH_FLOW.md."""

from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from itertools import product
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

import eighth_flow
import small_volume
import volume_cut
from middle_flow import compile_cpp

PARENT = "adcea007cb7ee09097d149dbea4f5edd282a60fb553b6aa51044d3ee26e5c4e0"
JET = "e566d2cf7f57bdd7f5d5e2ff428ebed8e4e4778db0c5eadc7b9a045d5916af3c"

# The last two charts prove a volume bound independently of the bands.
LABELS = (
    "band",
    "upper",
    "join",
    "jet",
    "lower",
    "middle",
    "deepjet",
    "deep",
    "ratio",
    "fine",
)
SCALAR = (3, 6, 8, 9)
X_BINS = {0: (12, 23), 1: (6, 23), 2: (6, 23), 4: (6, 128), 5: (6, 86), 7: (6, 24)}


def tiles():
    for i in range(len(LABELS)):
        if i in SCALAR:
            for j in {3: range(1), 6: range(8), 8: range(1, 22), 9: range(16)}[i]:
                yield i, 1, j
            continue
        n0, n1, j0, j1 = {
            0: (439, 473, 102, 109),
            1: (424, 440, 103, 109),
            2: (440, 447, 103, 109),
            4: (432, 447, 106, 111),
            5: (432, 447, 101, 105),
            7: (449, 462, 101, 106),
        }[i]
        for n, j in product(range(n0, n1), range(j0, j1)):
            yield i, 1, j, n


def source(i):
    if i in SCALAR:
        with TemporaryDirectory() as d:
            s = small_volume.source("jet", Path(d))
        parent = JET
    else:
        s = eighth_flow.source(8)
        parent = PARENT
    if sha256(s.encode()).hexdigest() != parent:
        raise ValueError("Solver parent changed")

    def sub(old, new):
        nonlocal s
        if s.count(old) != 1:
            raise ValueError(old)
        s = s.replace(old, new)

    if i in (8, 9):
        # Replace the entire small-volume angular and t cut. There is no
        # angular restriction. Only 96 A P D^2 >= 1 needs checking.
        start = s.index("    I u=I(108.)/256")
        stop = s.index("    if (P.r <= .25", start)
        sub(s[start:stop], "    if((96*A*P*D*D).hi()<1.){++cuts;return true;}\n")
        sub("count > 1500000", "count > 1000000")
        sub("P.x > 2.5", "P.x > 1.25")
        if i == 8:
            sub("n > 15", "n > 21")
        sub("I(1.375,1.375)", "I((n+.5)/8,1./16)" if i == 8 else "I((n+.5)/128,1./256)")
        sub("I((n + .5) / 16, 1. / 32)", "I(.5,.5)")
        return s

    if i in SCALAR:
        sub(
            "I(108.)/256, l=I(104.)/256",
            "I(112.)/256, l=I(106.)/256" if i == 3 else "I(462.)/1024, l=I(449.)/1024",
        )
        sub("t.lo()>0.125", "t.lo()>0.0625" if i == 3 else "t.lo()>0.015625")
        sub("count > 1500000", "count > 2500000" if i == 3 else "count > 4000000")
        return s

    sub(
        "n < 368 || n >= 444",
        "n < 449 || n >= 462"
        if i == 7
        else "n < 432 || n >= 447"
        if i == 4
        else "n < 424 || n >= 473",
    )
    lo, hi = X_BINS[i]
    sub("i = 6; i < 39;", f"i = {lo}; i < {hi};")

    mesh = "I v((j-100+.5)/64,1./128);"
    slope = "-(n<429?3.75:n<435?3.25:n<441?2.875:n<447?2.375:n<455?2:n<463?1.625:1.25)"
    if i == 4:
        mesh = "double h=1./(1<<(j-100)); I v(1.5*h,.5*h);"
        slope = "0"
    if i == 7:
        mesh = "I v((j-100+.5)/128,1./256);"
        slope = "-std::round(64*(1-2*mref)*(3-4*mref)/(2*mref*mref*mref*mref))/64"
    sub("I v((j-100+.5)/32,1./64);", mesh)
    sub(
        "tilt=-(n<376?13:n<384?11:n<392?9:n<400?8:n<412?6:n<420?5:n<432?4:3);",
        f"tilt={slope};",
    )

    region = {
        0: "t.hi()<.04166 || t.lo()>.125 || (V-8*z).hi()<0 || (V-9*z).lo()>0",
        1: "t.hi()<.0625 || t.lo()>.125 || (V-8*z).hi()<0",
        4: "t.hi()<.0009765625 || t.lo()>.03125 || (V-8*z).hi()<0",
        5: "t.hi()<.03125 || t.lo()>.0625 || (V-8*z).hi()<0",
        7: "t.hi()<.015625 || t.lo()>.046875 || (V-10*z).hi()<0",
    }[1 if i == 2 else i]
    sub("t.hi()<.125 || t.lo()>.625 || (V-8*z).hi()<0", region)
    if i == 0:
        sub(
            "I b=r;",
            """I b=t.lo()>=.0625?r:r*root(root(r));
      if(!((P.hi()>=.25 && P.lo()<=.5 && D.hi()>=.25 && D.lo()<=.375 && g.lo()<=13./64 && g.hi()>=7./64) ||
        (P.hi()>=.5 && P.lo()<=.75 && D.hi()>=.125 && D.lo()<=.25 && g.lo()<=8./64 && g.hi()>=6./64))){++cut; return true;}
""",
        )
    elif i in (1, 2):
        sub(
            "I b=r;",
            """I b=r;
      if(P.hi()<.25 || D.lo()>4 || (t.lo()>.041 && (V-9*z).hi()<0 &&
         !((P.hi()>=.25 && P.lo()<=.5 && D.hi()>=.25 && D.lo()<=.375 && g.lo()<=13./64 && g.hi()>=7./64) ||
          (P.hi()>=.5 && P.lo()<=.75 && D.hi()>=.125 && D.lo()<=.25 && g.lo()<=8./64 && g.hi()>=6./64)))){
         ++cut; return true;}
""",
        )
    else:
        first = "(9*P).hi()<2" if i == 7 else "g.hi()<.0625"
        sub(
            "I b=r;",
            f"""I b=r*root(root(r));
      if({first} || D.lo()>4 || P.lo()>2.75){{++cut;return true;}}
""",
        )
    if i in (0, 4):
        return s

    sub("j.X.lo() < .5 || j.X.hi() > 2.", "j.X.lo() < .875 || j.X.hi() > 2.")
    sub(
        "else if(c.d.hi()<.4999999)",
        """else if(c.d.lo()>.50000001&&c.d.hi()<.53999999){Mx=.319999;Px=.799999;Ex=.749999;Rx=1.099999;K=.91;C=.85;A0=1.87;Ac=.95;Ar=.28;upw=.94;lw=.29;}
    else if(c.d.hi()<.4999999)""",
    )
    if i in (2, 5, 7):
        sub(
            "else if(c.d.hi()<.4999999)",
            """else if(c.d.lo()>.53000001&&c.d.hi()<.57999999){Mx=.319999;Px=.619999;Ex=.734374;Rx=1.099999;K=.90;C=.78;A0=1.68;Ac=.86;Ar=.34;upw=.92;lw=.24;}
    else if(c.d.hi()<.4999999)""",
        )
    if i == 7:
        sub(
            "else if(c.d.hi()<.4999999)",
            """else if(c.d.lo()>.57000001&&c.d.hi()<.59999999){Mx=.229999;Px=.509999;Ex=.656249;Rx=1.099999;K=.88;C=.73;A0=1.58;Ac=.77;Ar=.37;upw=.90;lw=.22;}
    else if(c.d.hi()<.4999999)""",
        )
    return s


def record(key, output):
    i, *args = key
    row = volume_cut.record((3 if i in SCALAR else 0, *args), output)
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
        roots = 1 if i in SCALAR else X_BINS[i][1] - X_BINS[i][0]
        if (
            cells < roots
            or cells != 2 * (good + drops + cuts) - roots
            or not good + drops <= germs <= cells - cuts
            or i in SCALAR
            and good != 0
            or i not in SCALAR
            and cells != germs + cuts
            or depth > (57 if i in SCALAR else 61)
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
    with TemporaryDirectory(prefix="pc3461-ninth-") as d:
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
        order = sorted(keys, key=lambda k: k[0] not in SCALAR and k[0] in (0, 4))
        with ThreadPoolExecutor(args.jobs) as pool:
            outputs = dict(zip(order, pool.map(check, order)))
        lines = [outputs[k] for k in keys]
        audit(lines, parts)
        if args.record:
            with args.record.open("x") as f:
                f.write("\n".join(lines) + "\n")


if __name__ == "__main__":
    main()
