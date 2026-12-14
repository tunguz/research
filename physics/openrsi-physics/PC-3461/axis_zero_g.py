"""Jet exclusion on closed bins touching g=0. See AXIS_ZERO_G.md."""

from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from middle_flow import compile_cpp
import fifteen_small_x
from fifteen_small_x import K, VARIANTS, solver, t_double

THRESHOLD = 9
MAX_A = {2: 21, 3: 21, 4: 21, 5: 13, 6: 12, 7: 12, 8: 1}
REFINED = ((13, 4), (15, 4))
PARENT = {
    "long": "9a907bc07f4757b4722f0dbc9c32bf7dfc5a868af793b1526e3f100038222d46",
    "med": "0ad144632fc4ec356c44b0f76e50f72c53f4449e51d1e0bf4edf691a2f96120f",
    "short": "60c486acfeab9c20214d7ff625ef64d0c47ba50dfd0e0e6d4f126b0af02d2dcb",
}


def margins():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    m = Q(509, 1024)
    assert m == Q(".4970703125")
    assert 2 * t_double(m) > Q(1, 8192) == Q(".0001220703125")
    assert K(m) < Q(".001459")
    assert Q(1, 8 * 8192) < Q(".0000159")
    assert Q(9, 2 * 8 * 8192) < Q(1, 64) ** 2
    assert Q(1, 32) == 8 * Q(1, 2) ** 8 == Q(2, 9) * Q(3, 8) ** 2
    assert Q(1, 8 * 8192) < Q(1, 40) ** 3
    assert THRESHOLD == 9
    for p, h, j in ((Q(2, 9), 120, 8), (Q(1, 4), 128, 7), (Q(11, 8), 300, 4)):
        assert Q(1, 8 * 8192) <= p / h**2
        assert p / (Q(1, h) + Q(20, 39 * 2**j)) > fifteen_small_x.exp_bounds(Q(3))[1]
    assert 16 * m**6 * (1 - m) ** 2 * 4**4 / Q(11, 4) > Q("5.68")
    assert 4 * Q(11, 4) * Q(1, 8 * 8192) / 4**4 == Q(11, 4096**2)
    assert 4 * Q(1, 8 * 8192) * Q(THRESHOLD, 4096) == Q(THRESHOLD, 8192**2)
    assert Q(11, 4) / 4**6 <= Q(THRESHOLD, 4096)
    print("PASS exact bounds for the g=0 grid", flush=True)


def tiles():
    rows = []
    for j, stop in MAX_A.items():
        d = Q(1, 2**j)
        for a in range(1, stop + 1):
            p = max(Q(a, 8), Q(2, 9))
            if p * d * d <= Q(1, 32):
                rows.append((a, 0, j))
    assert len(rows) == 79
    cells = []
    for a, i, j in rows:
        if (a, j) not in REFINED:
            cells.append(("base", a, i, j))
            continue
        for k in range(16):
            if Q(k, 1024) ** 2 * Q(a, 8) > Q(".000016"):
                continue
            for u in range(2 ** (7 - j), 2 ** (8 - j)):
                cells.append(("fine", a, k, u))
    for j in range(5, 7):
        for a in range(MAX_A[j] + 1, 22):
            p, P = Q(a, 8), Q(a + 1, 8)
            for i in range(16):
                g, G = Q(i, 1024), Q(i + 1, 1024)
                if p * g * g > Q(".000016"):
                    continue
                for u in range(2 ** (7 - j), 2 ** (8 - j)):
                    D = Q(u + 1, 128)
                    if (
                        4096 * P * D * D < THRESHOLD
                        or (8192 * 2 * G * P * D) ** 2 < THRESHOLD
                    ):
                        continue
                    cells.append(("angle", a, i, u))
    assert len(cells) == len(set(cells)) == 200
    assert all((a, 0, j) in rows and 4 <= j <= 7 for a, j in REFINED)
    return cells


def source(variant):
    s = fifteen_small_x.source("low", variant)
    if sha256(s.encode()).hexdigest() != PARENT[variant]:
        raise ValueError("Review parent jet solver")

    def sub(before, after):
        nonlocal s
        if s.count(before) != 1:
            raise ValueError(before)
        s = s.replace(before, after)

    sub("K.lo()>.00290", "K.lo()>.00146")
    sub("(G*G*P).lo()>.000062 || (G*G*P).hi()<.000014", "(G*G*P).lo()>.000016")
    sub("double l=.494140625,r=.5;", "double l=.4970703125,r=.5;")
    sub("t.lo()>.00048828125 || t.hi()<.0001220703125", "t.lo()>.0001220703125")
    begin = s.index("    if (t.lo() > .00005")
    end = s.index("      if (test(a, Pars(m, t), t))", begin)
    s = (
        s[:begin]
        + """    if (P.lo() > .003 && D.lo() > 0) {
      if (((6*G-4)*G*P+P*P+2*G*D).hi()<0) {
        ++cut;
        return true;
      }
"""
        + s[end:]
    )
    sub(
        "I T0 = 1 / (1 + D0 / (2 * G0 * (1 - h)));",
        """I a0ratio = 2*G0*(1-h);
  I T0 = a0ratio/(D0+a0ratio);""",
    )
    sub(
        "I S = chi - logarithm(h / G0) / logarithm(t);",
        """I iq;
  if (t.lo()>1.e-8) {
    I vol = -logarithm(t);
    if (vol.lo()<=0) throw Bad{};
    iq=1/vol;
  } else {
    double top=max(0x1p-24,min(t.hi(),0x1p-13));
    iq=I(.5,.5)/(-logarithm(I(top)));
  }
  I S=chi+iq*logarithm(P0/(G0+D0/(2*(1-h))))/3;""",
    )
    sub(
        "if (n<0 || n>21 || i<0 || i>21 || j<0 || j>=16)",
        "if (n<1 || n>21 || i!=0 || j<2 || j>24)",
    )
    sub(
        "I((j+.5)/8,1./16)",
        "(j==2?I(5./16,1./16):I(1.5*std::ldexp(1.,-j),.5*std::ldexp(1.,-j)))",
    )
    return s


def refined():
    s = source("med")
    s = s.replace(
        "if (n<1 || n>21 || i!=0 || j<2 || j>24)",
        "if (n<1 || n>21 || i<0 || i>15 || j<0 || j>=16)",
    )
    s = s.replace("  double d=1./64;", "  double d=1./1024;")
    s = s.replace(
        "(j==2?I(5./16,1./16):I(1.5*std::ldexp(1.,-j),.5*std::ldexp(1.,-j)))",
        "I((j+.5)/128,1./256)",
    )
    if (
        sha256(s.encode()).hexdigest()
        != "7021943059109a9ea4dfb6c67cb74d14d69662b3662b7c104e1fee1cd49b9d8f"
    ):
        raise ValueError("Review the refinement")
    return s


def angular(large):
    s = refined()
    if large:
        s = s.replace(
            "Box u = start(j, t, 24, .3125, sh);",
            "Box u = start(j, t, 24, .28125, sh);",
        )
    s = s.replace(
        "K.lo()>.00146",
        f"K.lo()>.00146 || (K*K*67108864).hi()<{THRESHOLD} || "
        f"(4096*P*D*D).hi()<{THRESHOLD}",
    )
    expected = (
        "33e71a2563e8b7f4e4d055088debc9377a2ac2741b5c666c382414735d2d0e67",
        "2cad6e117cd8ce1105a1cfdc8fb9c42dbc4a2a9330d46bb4fbc085ca62455fa4",
    )
    if sha256(s.encode()).hexdigest() != expected[large]:
        raise ValueError("Review the angular solver")
    return s


def audit(lines):
    expected = set(tiles())
    totals = [0] * 7
    deepest = 0
    for line in lines:
        part, status, *fields = line.split()
        *key, nodes, germs, work, good, drops, cuts, depth = map(int, fields)
        if status != "PASS" or (part, *key) not in expected:
            raise ValueError(line)
        expected.remove((part, *key))
        counts = (1, nodes, germs, work, good, drops, cuts)
        if (
            min(counts) < 0
            or not 0 <= depth <= 55
            or nodes != 2 * (good + drops + cuts) - 1
            or not good + drops <= germs <= nodes - cuts
        ):
            raise ValueError(line)
        totals = [x + y for x, y in zip(totals, counts)]
        deepest = max(deepest, depth)
    if expected:
        raise ValueError(f"Missing {len(expected)} tiles")
    print("Tiles, nodes, axis attempts, steps, tangent tests, exclusions, cuts, depth")
    print("PASS g=0", *totals, deepest)


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    p = ArgumentParser(description=__doc__)
    p.add_argument("--jobs", type=int, default=5)
    mode = p.add_mutually_exclusive_group()
    mode.add_argument("--audit", type=Path)
    mode.add_argument("--record", type=Path)
    mode.add_argument("--source", type=Path)
    mode.add_argument(
        "--sample", type=Path, help="Check a full record and replay one tile per solver"
    )
    args = p.parse_args()
    margins()
    if args.audit:
        print("Log audit only")
        audit(args.audit.read_text().splitlines())
        return
    with TemporaryDirectory(prefix="pc3461-gzero-") as temp:
        folder = Path(temp)
        if args.source:
            args.source.mkdir()
        for name in list(VARIANTS) + ["fine", "angle", "upper"]:
            cpp = (args.source or folder) / (name + ".cpp")
            if name in ("angle", "upper"):
                cpp.write_text(angular(name == "upper"))
            else:
                cpp.write_text(refined() if name == "fine" else source(name))
            if not args.source:
                compile_cpp(cpp, folder / name)
        if args.source:
            return

        def variant(cell):
            part, *key = cell
            if part == "angle":
                name = "upper" if key[0] >= 18 else "angle"
            else:
                name = "fine" if part == "fine" else solver(key)
            return name

        def attempt(cell):
            name = variant(cell)
            part, *key = cell
            proc = run([folder / name, *map(str, key)], text=True, stdout=-1)
            if proc.returncode or proc.stdout.split()[:4] != ["PASS", *map(str, key)]:
                raise RuntimeError(f"Unresolved {key}\n{proc.stdout}")
            return part + " " + proc.stdout.strip()

        keys = list(tiles())
        if args.sample:
            saved = args.sample.read_text().splitlines()
            audit(saved)
            rows = {}
            for row in saved:
                part, _, *fields = row.split()
                rows[(part, *map(int, fields[:3]))] = row
            chosen = {}
            for k in sorted(keys, key=lambda k: abs(int(rows[k].split()[-5]) - 150000)):
                chosen.setdefault(variant(k), k)
            keys = list(chosen.values())
        with ThreadPoolExecutor(args.jobs) as pool:
            lines = list(pool.map(attempt, keys))
        if args.sample:
            for k, line in zip(keys, lines):
                if rows[k] != line:
                    raise ValueError((k, line, rows[k]))
                print("PASS sample", variant(k), line)
            return
        audit(lines)
        if args.record:
            with args.record.open("x") as f:
                f.write("\n".join(lines) + "\n")


if __name__ == "__main__":
    main()
