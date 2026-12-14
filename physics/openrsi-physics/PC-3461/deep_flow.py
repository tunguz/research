"""Six-z and direction tests in DEEP_FLOW.md. Requires Clang C++20."""

from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

import compact_flow
import trijet
from middle_flow import compile_cpp
from tube import read

LABELS = ("band", "negative", "positive", "axis", "corner")


def source(case):
    if case not in range(len(LABELS)):
        raise ValueError(case)

    def change(old, new):
        nonlocal s
        if s.count(old) != 1:
            raise ValueError(old)
        s = s.replace(old, new)

    if case >= 3:
        s = trijet.flow_source()
        if (
            sha256(s.encode()).hexdigest()
            != "c15261a95697fbd08470d9c6f267e31618fe296d4888bcabd1ced3bf4f81d19a"
        ):
            raise RuntimeError("The TRIJET flow has changed")
        # The three slots inherited from Input now carry P, g, D.
        s = (
            s[: s.index("Box start(Input")]
            + "\n"
            + read("deep_axis.cpp")
            + s[s.index("// Only the homogeneous errors") : s.index("struct Test {")]
            + read("deep_jets.cpp")
        )
        if case == 4:
            change("P.hi() < .11", "P.hi() < .44")
            change("> .0078125", "> .015625")
            change("< .00077", "< .00000075")
            change(
                "t.lo() > .0625 || t.hi() < .015625",
                "t.lo() > .125 || t.hi() < .0000152587890625",
            )
            change("t.lo() > .003", "t.lo() > 0x1p-18")
            change(
                "I r4 = root(root(t)), r = r4 * root(r4);",
                "I r4=root(root(t)),r=r4*root(root(r4))*root(root(root(r4)));",
            )
            change("(V - 5 * z).hi()", "(V - 6 * z).hi()")
            change(
                "((V - 6 * z).lo() > 0 &&\n           ((r - G).hi()", "((r - G).hi()"
            )
            change("D * r).hi() < 0)))", "D * r).hi() < 0))")
            change("++restarts > 27000", "++restarts > 140000")
        return s
    s = compact_flow.source(5)
    if (
        sha256(s.encode()).hexdigest()
        != "3b2cef35a01726a92c8788a890fc28656cbdb118d487fb524faba30545392a5a"
    ):
        raise RuntimeError("The COMPACT_FLOW solver has changed")
    # Evaluate the exact affine displacement and derivative by bracketing
    # k = g_hat/m. It is independent of the width of the X interval.
    change(
        """  I V=-logarithm(t), B=-logarithm(X)+I(.03125,.03125)*sq(V);
  u.slope=X*B/(t*V)-sh.a;""",
        """  I V=-logarithm(t);
  I L0=2-2*m, J0=2-4*m;
  auto bisect=[&](bool lower) {
    double l=0,r=1;
    for(int i=0;i<19;i++){
      double y=(l+r)*.5;
      I q=y;
      I f=4*(1-m*q)*(L0*t-q*q*q)-L0*J0*q*q*q/t;
      if(lower?f.lo()>0:f.hi()>0) l=y;
      else r=y;
    }
    return lower?l:r;
  };
  double a=bisect(true), b=bisect(false);
  I k((a+b)*.5,(b-a)*.5), H=m*k;
  I T0=1/(1+L0*J0/(4*t*(1-H)));
  I chi=(2-T0)/(3+H*(1-T0)/(1-H));
  u.slope=X*(chi+logarithm(k/X)/V)/t-sh.a;""",
    )
    change("X.x>.45 && z.x>.1", "X.x>.38 && z.x>.085")
    change(
        "(V-4*z).hi()<0 || (V-5*z).lo()>0",
        "(V-6*z).hi()<0" if case else "(V-5*z).hi()<0",
    )
    change(
        "++restarts > 160000", "++restarts > 90000" if case else "++restarts > 130000"
    )
    if case:
        change("side ? 102", "side ? 101")
    change(
        "i = 6; i < 86",
        ["i = 6; i < (n<120?86:32)", "i = 16; i < 64", "i = 6; i < 16"][case],
    )
    root = (
        "I r4=root(rt),r=r4*root(root(r4))*root(root(root(r4)));"
        if case
        else "I r4=root(rt),r=root(r4)*r4;"
    )
    impossible = (
        "(2*(1-g*r)*(P-g*r*r*r)-D*r*r*r).lo()>0"
        if case == 1
        else "(r-g).hi()<0 || (2*(r-g)*(P*r*r*r-g)-D*r).hi()<0"
    )
    guard = "" if case else "if((V-6*z).lo()>0)"
    change(
        "I h=t3;",
        f"""I h=t3;
      {guard}{{
        {root}
        if({impossible}){{++cut;return true;}}
      }}""",
    )
    return s


def tiles():
    for case in range(3):
        js = (
            list(range(9, 12)) + list(range(104, 124))
            if case
            else list(range(7, 12)) + list(range(102, 124))
        )
        for n in range(86, 115) if case else range(85, 128):
            for j in js:
                yield (case, 1, j, n)
    for case in (3, 4):
        for i in range(22) if case == 3 else range(3, 22):
            for j in range(16 if case == 3 else 12):
                for k in range(24 if case == 3 else 10):
                    yield (case, i, j, k)


def record(key, output):
    row = output.split()
    if key[0] < 3:
        if (
            len(row) != 16
            or row[::2] != "cells depth failed good exclusions cut germs steps".split()
        ):
            raise ValueError(output)
        nodes, depth, failed, good, drops, cut, germs, steps = map(int, row[1::2])
        if failed:
            raise ValueError(output)
    else:
        if len(row) != 11 or row[:4] != ["PASS", *map(str, key[1:])]:
            raise ValueError(output)
        nodes, germs, steps, good, drops, cut, depth = map(int, row[4:])
    return " ".join(map(str, (*key, nodes, germs, steps, good, drops, cut, depth)))


def audit(lines):
    expected = set(tiles())
    seen = set()
    totals = [Counter() for _ in LABELS]
    depths = [0] * len(LABELS)
    for line in lines:
        data = tuple(map(int, line.split()))
        key = data[:4]
        if len(data) != 11 or key not in expected or key in seen or min(data[4:]) < 0:
            raise ValueError(line)
        seen.add(key)
        c, _, _, n = key
        nodes, germs, steps, good, drops, cut, depth = data[4:]
        roots = [80 if n < 120 else 26, 48, 10, 1, 1][c]
        if (
            nodes < roots
            or nodes != 2 * (good + drops + cut) - roots
            or not good + drops <= germs <= nodes - cut
            or (c < 3 and germs + cut != nodes)
            or depth > (61 if c < 3 else 55)
        ):
            raise ValueError(line)
        totals[c].update(
            tiles=1, nodes=nodes, steps=steps, transverse=good, excluded=drops, cuts=cut
        )
        depths[c] = max(depths[c], depth)
    if seen != expected:
        raise ValueError("Incomplete tile cover")
    for label, total, depth in zip(LABELS, totals, depths):
        print("PASS", label, dict(total), "max depth", depth)
    print("Total", dict(sum(totals, Counter())))


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=8)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--source", type=Path)
    mode.add_argument("--record", type=Path)
    mode.add_argument("--audit", type=Path)
    args = parser.parse_args()
    if args.audit:
        print("Counts only, no integrations")
        audit(args.audit.read_text().splitlines())
        return
    if args.source:
        args.source.mkdir()
        for i, label in enumerate(LABELS):
            (args.source / (label + ".cpp")).write_text(source(i))
        return
    with TemporaryDirectory(prefix="pc3461-deep-") as temp:
        binaries = []
        for i, label in enumerate(LABELS):
            path = Path(temp) / (label + ".cpp")
            path.write_text(source(i))
            binary = path.with_suffix("")
            compile_cpp(path, binary)
            binaries.append(binary)

        def check(key):
            result = run([binaries[key[0]], *map(str, key[1:])], stdout=-1, text=True)
            if result.returncode:
                raise RuntimeError(
                    f"Unresolved tile {key} (exit {result.returncode})\n{result.stdout}"
                )
            return record(key, result.stdout)

        jobs = list(tiles())
        order = sorted(
            jobs, key=lambda k: (k[0] > 2 and k[3] != 0, k[0] == 1, k[0] == 3)
        )
        with ThreadPoolExecutor(args.jobs) as pool:
            done = dict(zip(order, pool.map(check, order)))
        lines = [done[j] for j in jobs]
        audit(lines)
        if args.record:
            with args.record.open("x") as f:
                f.write("\n".join(lines) + "\n")


if __name__ == "__main__":
    main()
