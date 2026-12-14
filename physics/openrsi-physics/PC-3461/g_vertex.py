"""Reintegrate the five negative-direction charts in G_VERTEX.md."""

from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from middle_flow import compile_cpp
import negative_jets

LABELS = ("regular", "lower", "paired", "vertex", "outer")


def vertex(outer):
    """Use (g, P/(P+D), P+D), with normalized variation of g equal to -g."""
    s = Path(__file__).with_name("vertex_entry.cpp").read_text()
    if (
        sha256(s.encode()).hexdigest()
        != "70e591de67aef1902c258b9df0ae8bd4277690a6f03f07959cde05f0d196e7dc"
    ):
        raise ValueError("Changed vertex entry solver")

    def sub(old, new):
        nonlocal s
        assert s.count(old) == 1, old
        s = s.replace(old, new)

    sub("which ? (1+2.5*(2+1.5*expon))*.5 : 2.", "100." if outer else "1540.")
    sub(
        "which?I(2.5,2.5):I(0.,.75); if(which && lam.hi()<=.25)u.dlambda=I(.5,.5)*22*lam.hi()",
        "197*lam*(1-lam)*I(.5,.5)" if outer else "3079*lam*(1-lam)*I(.5,.5)",
    )
    sub(
        "G=R.mul(r,q0), P=which?M:R.mul(r,q1), D=which?R.mul(r,q1):M",
        "G=M, P=R.mul(r,q0), D=R.mul(r,q1)",
    )
    sub(
        "gp = mul(q0,P), gd=mul(q0,D), pd=mul(q1,M)",
        "gp = mul(q0,M), gd=mul(q1,M), pd=mul(q0,D)",
    )
    sub("mul(q0,pd)", "mul(q0,gd)")
    sub("26,which?.3125:.5", "28,.1875")
    sub(
        "if(which<0||which>1||expon!=24||j<(which?2598:1578)||j>=(which?2606:1586))",
        "if(which!=2||expon!=30||j<1023||j>1023)"
        if outer
        else "if(which!=2||expon!=40||j<1023||j>1023)",
    )
    return s


def source(case):
    if case >= 3:
        return vertex(case == 4)
    s = negative_jets.outer()
    if (
        sha256(s.encode()).hexdigest()
        != "97a52d7b708b522034da0d0024a66e6218fe86a4650e8cf152abd5cca3093a9a"
    ):
        raise ValueError("Changed regularized solver")

    def sub(old, new):
        nonlocal s
        if s.count(old) != 1:
            raise ValueError(old)
        s = s.replace(old, new)

    # With E=(P+D)/g the input called J in the solver is E, and
    # the local variable J is 2(E-ell). Both ranges include ell=0.
    left, n0, lo_i, hi_i, vol, ell, cap = [
        (".125", 2, -10, 5, 20, 15, 30000),
        (".0625", 1, -10, 6, 20, 12, 150000),
        (".1875", 3, -40, 4, 48, 44, 18000),
    ][case]
    sub("G.hi() < .375", "G.hi() < " + left)
    sub("(J * G).lo() > 1", "(J * G).lo() > 8")
    sub("double l = .40625, r = .5;", "double l = .4990234375, r = .5;")
    lo = s.index("    if (t.lo() > .125)")
    hi = s.index("    if (test(a, Pars", lo)
    s = s[:lo] + f"    if (t.lo() > 0x1p-{vol}) {{++cut; return true;}}\n" + s[hi:]
    sub(
        "n < 6 || n > 15 || i < -30 || i > 0 || j < 0 || j >= 4",
        f"n < {n0} || n > 15 || i < {lo_i} || i > {hi_i} || j != 0",
    )
    sub("I((j + .5) * d * .5, d * .25)", f"I(0x1p-{ell},0x1p-{ell})")
    sub(
        "i == -30 ? I(d, d) : I(1.5 * d, .5 * d)",
        "I(1.5 * d, .5 * d)"
        if case == 2
        else "i == -10 ? I(d, d) : I(1.5 * d, .5 * d)",
    )
    sub("++restarts > 750000", f"++restarts > {cap}")
    if case != 2:
        sub("I Cc(-.4375, .0625);", "I Cc(-.171875,.171875);")
        return s

    # Keep the same time step for both endpoint vectors. Remove the log
    # refinement since these bounding vectors need not give the actual c.
    sub("D.hi() < -.001 || D.lo() > .001", "D.hi()< -0x1p-32 || D.lo()>0x1p-32")
    sub(
        "double cut, Shear sh) {",
        "double cut, Shear sh, I Cc, int &sign) { (void)m; (void)t;",
    )
    s = s[: s.index("  I Cc(-.4375, .0625);")] + s[s.index("  I S = chi + Cc;") :]
    sub(
        "u.slope = {1., L * (1 - 3 * S) / D, de / D};",
        "sign = D.lo() > 0 ? 1 : -1;\n    u.slope = {1., L * (1 - 3 * S) / D, de / D};",
    )
    sub(
        "bool cone(const Box &u, const Pars &c) {",
        "unsigned cone(const Box &u, const Pars &c, int sign) {",
    )
    sub(
        "    for (auto &row : rows) {",
        "    unsigned mask=0, bit=1;\n    for (auto &row : rows) {",
    )
    a = s.index("        return true;", s.index("    unsigned mask=0"))
    b = s.index("  } catch (Bad &)", a)
    s = (
        s[:a]
        + """        mask |= bit;
      bit <<= 1;
    }
    auto addrow=[&](bool ok){ if(ok) mask |= bit; bit <<= 1; };
    addrow(pass(.80,.20,.4,.75)); addrow(pass(.45,.09,.45,.75));
    addrow(pass(.60,.14,.45,.75)); addrow(pass(.87,.24,.4,.5));
    addrow(pass(.80,.15,.65,1.)); addrow(pass(.80,.10,.8,1.5));
    if(!mask) return 0;
    assert(dP.lo()>0 || dP.hi()<0);
    return mask | ((sign*dP.x>0)?(1u<<31):0u);
"""
        + s[b:]
    )
    sub(
        "bool solve(Box u, const Pars &c) {",
        "bool solve(Box u, Box v, const Pars &c, int a, int b) {",
    )
    sub(
        "if (cone(u, c)) {",
        """unsigned first=cone(u,c,a), second=first?cone(v,c,b):0;
        if ((first & second & 0xffffffu) && ((first^second)>>31)==0) {""",
    )
    sub(
        "u = advance(u, step(u));",
        """double h=step(u);
        u = advance(u,h);
        v = advance(v,h);""",
    )
    sub(
        """      Box u = start(j, c.m, t, 16, .5, sh);
      ok = solve(u, c);""",
        """      int a=1,b=1;
      Box u = start(j, c.m, t, 16, .5, sh, -I(1.)/3, a);
      Box v = start(j, c.m, t, 16, .5, sh, -11./32, b);
      ok = solve(u, v, c, a, b);""",
    )
    return s


def tiles():
    for n in range(2, 16):
        for i in range(-9 if n == 15 else -10, 6):
            yield (0, n, i, 0)
    for i in range(-10, 7):
        if i != 3:  # E in (8,16) has a scalar bound only.
            yield (1, 1, i, 0)
    for i in range(-40, -9):
        yield (2, 15, i, 0)
    for i in range(16):
        yield (3, 2, 40, 1023, i)
        yield (4, 2, 30, 1023, i)


def bounds():
    assert Q(1, 8) * Q(1, 2**20) / Q(1, 8) ** 3 == Q(1, 2**14)
    assert Q(1, 8) * Q(1, 2**20) / Q(1, 16) ** 3 == Q(1, 2**11)
    assert 4 * 16 + Q(1, 2**11) < 128 and 4 * 8 + Q(1, 2**14) < 64
    assert Q(1, 8) * Q(1, 2**48) / Q(15, 16) ** 3 < Q(1, 2**43)
    assert 2**48 < Q(15, 8) ** 96
    g = Q(1023, 1024)
    assert Q(1, 3) + Q(1, 2**40) / (3 * g) - Q(171, 512) < -Q(1, 1537)
    assert 1537 + 2 < 1540 and 2 * 1537 + 3 == 3077 < 3079
    assert Q(1, 3) + Q(1, 2**30) / (3 * g) - Q(11, 32) < -Q(1, 97)
    assert 97 + 2 < 100 and 2 * 97 + 3 == 197
    assert g**1538 * 8 > 1
    m = Q(639, 1280)
    assert Q(511, 1024) < m and 2 * m**3 * (1 - m) > Q(124, 1000)
    assert Q(1, 2**23) < Q(1, 128) ** 3
    assert 15 * Q(1, 16) ** 2 * (Q(1, 16) + Q(256, 127)) < Q(124, 1000)
    assert 5**32 * 2 ** (58 * 32) < 15 ** (16 * 31)
    assert 11**16 > 2**55 and 4 * 2**53 < 11**16
    print("PASS rational jet, direction and angular bounds")


def record(key, output):
    case, *args = key
    z = output.split()
    if case >= 3:
        if z[::2] != "cells good excluded steps depth".split() or len(z) != 10:
            raise ValueError(output)
        nodes, good, drops, steps, depth = map(int, z[1::2])
        counts = (nodes, nodes, steps, good, drops, 0, depth)
    else:
        if z[:4] != ["PASS", *map(str, args)] or len(z) != 11:
            raise ValueError(output)
        counts = tuple(map(int, z[4:]))
    return " ".join(map(str, (*key, *counts)))


def audit(lines):
    expected = set(tiles())
    totals = [[] for name in LABELS]
    for line in lines:
        z = tuple(map(int, line.split()))
        key = z[:-7]
        if key not in expected:
            raise ValueError(line)
        expected.remove(key)
        cells, attempts, steps, good, drop, cut, depth = z[-7:]
        if (
            min(z[-7:]) < 0
            or cells != 2 * (good + drop + cut) - 1
            or attempts + cut != cells
            or steps < good
            or depth > (38 if key[0] >= 3 else 91)
        ):
            raise ValueError(line)
        totals[key[0]].append(z[-7:])
    if expected:
        raise ValueError(f"Missing {len(expected)} tiles")
    for case, rows in enumerate(totals):
        print(
            "PASS",
            LABELS[case],
            len(rows),
            *[sum(a) for a in list(zip(*rows))[:-1]],
            max(row[-1] for row in rows),
        )
        print("Source", case, sha256(source(case).encode()).hexdigest())
    print(
        "Total",
        len(lines),
        "tiles",
        sum(row[2] for rows in totals for row in rows),
        "trial steps",
    )


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    p = ArgumentParser(description=__doc__)
    p.add_argument("--jobs", type=int, default=6)
    mode = p.add_mutually_exclusive_group()
    for arg in ("audit", "sample", "source", "record"):
        mode.add_argument("--" + arg, type=Path)
    opt = p.parse_args()
    bounds()
    keys = list(tiles())
    if opt.audit or opt.sample:
        lines = (opt.audit or opt.sample).read_text().splitlines()
        audit(lines)
        if opt.audit:
            return
        saved = {tuple(map(int, s.split()[:-7])): s for s in lines}
        keys = [
            (0, 3, 2, 0),
            (1, 1, 2, 0),
            (2, 15, -38, 0),
            (3, 2, 40, 1023, 7),
            (4, 2, 30, 1023, 7),
        ]
    with TemporaryDirectory(prefix="pc3461-g-vertex-") as temp:
        if opt.source:
            opt.source.mkdir()
        bins = []
        for i, name in enumerate(LABELS):
            f = (opt.source or Path(temp)) / (name + ".cpp")
            f.write_text(source(i))
            bins.append(f.with_suffix(""))
            if not opt.source:
                compile_cpp(f, bins[i])
        if opt.source:
            return

        def one(key):
            proc = run(
                [bins[key[0]], *map(str, key[1:])], capture_output=True, text=True
            )
            if proc.returncode:
                raise RuntimeError((key, proc.stdout, proc.stderr))
            return record(key, proc.stdout)

        order = sorted(keys, key=lambda k: (k != (1, 1, 4, 0), -k[0]))
        with ThreadPoolExecutor(opt.jobs) as pool:
            answers = dict(zip(order, pool.map(one, order)))
        if opt.sample:
            for key in keys:
                if saved[key] != answers[key]:
                    raise ValueError(key)
                print("PASS sample", answers[key])
            return
        lines = [answers[key] for key in keys]
        audit(lines)
        if opt.record:
            with opt.record.open("x") as f:
                f.write("\n".join(lines) + "\n")


if __name__ == "__main__":
    main()
