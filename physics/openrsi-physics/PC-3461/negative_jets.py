"""Replay the physical-coordinate covers in NEGATIVE_JETS.md."""

from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

import trijet
from middle_flow import compile_cpp


def reference():
    s = trijet.flow_source()
    if (
        sha256(s.encode()).hexdigest()
        != "c15261a95697fbd08470d9c6f267e31618fe296d4888bcabd1ced3bf4f81d19a"
    ):
        raise RuntimeError("The calculation in TRIJET.md has changed")

    return s


def band():
    # Same regularized flow and cone. Only the admissible input
    # ranges and cuts change on the band 5z to 6z.
    s = outer()

    def sub(x, y):
        nonlocal s
        if s.count(x) != 1:
            raise ValueError(x)
        s = s.replace(x, y)

    sub("I Cc(-.4375, .0625);", "I Cc(-.25,.25);")
    sub("I(min(.125, t.hi()))", "I(min(.132,t.hi()))")
    sub(
        "J.hi() < 0 || G.hi() < .375 || G.lo() > 1",
        "G.hi()<.1875 || G.lo()>1 || J.hi()<0 || J.lo()>3",
    )
    sub(
        "K.lo() > .03 || P.lo() > .125 ||\n        (J * G).lo() > 1",
        "K.lo()>.015625 || P.lo()>.125 || P.hi()<.00390625",
    )
    sub("double l = .40625, r = .5;", "double l=.46875,r=.5;")
    first = s.index("    if (t.lo() > .125)")
    s = (
        s[:first]
        + """    if(t.lo()>.132 || t.hi()<.049 || (4*P-2*m*(1-m)).lo()>0){
      ++cut;return true;
    }
"""
        + s[s.index("    if (t.lo() > 0) {", first) :]
    )
    sub(
        "if ((-logarithm(t) - 6 * (3 * m - 1)).hi() < 0)",
        "I V=-logarithm(t),z=3*m-1;\n        if((V-5*z).hi()<0 || (V-6*z).lo()>0)",
    )
    sub("n < 6 || n > 15 || i < -30 || i > 0", "n<3||n>15||i< -8||i>1")
    sub("i == -30 ? I(d, d) : I(1.5 * d, .5 * d)", "I(1.5*d,.5*d)")
    return s


def scalar(directory):
    if (
        sha256(Path(__file__).with_name("trijet.cpp").read_bytes()).hexdigest()
        != "b9c02233b0fbab4c22bda1e5e9e3c65c7ecbdcd94dec156011d77c331aac338f"
    ):
        raise RuntimeError("The scalar calculation in TRIJET.md has changed")
    s = trijet.scalar_source(directory)
    s = s.replace("side < 0 || side > 2", "side != 1")
    s = s.replace(
        "double limit = upper || small ? 1. : (P.lo() > .03125 ? .125 : .25);",
        "double limit=.125;",
    )
    return (
        s[: s.index("    if (small) {")]
        + """    if(t.lo()>.125){++cuts;return true;}
    double v=min(.125,t.hi());
    I r=root(root(I(v))),w=root(r),alpha=r*w;
    if((2*(1-g*alpha)*(A-g*g*g*w)-D*g*g*w).lo()>0){
      ++cuts; return true;
    }
    if(g.lo()>.375 && P.hi()<.125 && D.hi()<.5 && K.hi()<.03){
      ++charts; return true;
    }
"""
        + s[s.index("    if (P.r <= .25") :]
    )


def outer():
    # Reuse the Taylor enclosures in six dimensions. Only the field,
    # initial data, physical observables and domain change.
    s = reference().replace(", 5>", ", 6>").replace("< 5;", "< 6;")
    text = Path(__file__).with_name("negative_flow.cpp").read_text()
    blocks = dict(part.split("\n", 1) for part in text.split("// Section ")[1:])

    def splice(first, last, label):
        nonlocal s
        i = s.index(first)
        s = s[:i] + blocks[label] + s[s.index(last, i) :]

    splice("  void bilinear(", "};\nconstexpr int deg", "Majorants")
    splice("    Acc x[9]", "  Abs tail,", "Propagation")
    splice("Box start(", "// Only the homogeneous", "Initial data")
    splice("I reconstruct(", "  if (r.lo() < .1)", "Cuts")
    splice("bool cone(", "  I sqrt2 = root", "Cone input")
    s = s.replace("  bool vertex = true;\n  JT a", "  JT a")
    s = s.replace("if (++n > 6)", "if (++n > 8)")
    s = s.replace(
        "The three variables are the sheared g, L and J.",
        "The three variables are the sheared g, L and E.",
    )
    s = (
        s[: s.index("// One time step")]
        + "// Time step in (R,G,A,L,W,N).\n"
        + s[s.index("End rawstep(") :]
    )
    return s[: s.index("struct Test {")] + blocks["Cover"]


def tiles(part):
    if part == "scalar":
        return [(1, n) for n in range(16)]
    if part == "band":
        return [(n, i, j) for n in range(3, 16) for i in range(-8, 2) for j in range(4)]
    if part == "outer":
        return [
            (n, i, j) for n in range(6, 16) for i in range(-30, 1) for j in range(4)
        ]
    raise ValueError(part)


def audit(lines, parts):
    rows = {}
    for line in lines:
        part, status, *fields = line.split()
        fields = tuple(map(int, fields))
        key = (part, fields[:-7])
        if part not in parts or status != "PASS" or key in rows:
            raise ValueError(line)
        count, germs, work, kept, drops, cuts, depth = fields[-7:]
        if (
            min(fields[-7:]) < 0
            or count != 2 * (kept + drops + cuts) - 1
            or not drops + (kept if part != "scalar" else 0) <= germs <= count - cuts
        ):
            raise ValueError(line)
        rows[key] = fields[-7:]
    if set(rows) != {(p, k) for p in parts for k in tiles(p)}:
        raise ValueError("Incomplete cover")
    for p in parts:
        data = [rows[p, k] for k in tiles(p)]
        totals = [sum(c) for c in list(zip(*data))[:-1]]
        print(
            "PASS",
            p,
            len(data),
            "tiles",
            *totals,
            "max depth",
            max(r[-1] for r in data),
        )


def main():
    options = ("scalar", "band", "outer")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--part", choices=options)
    parser.add_argument("--jobs", type=int, default=5)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--record", type=Path)
    mode.add_argument("--audit", type=Path)
    mode.add_argument("--source", type=Path, help="fresh source directory")
    args = parser.parse_args()
    parts = (args.part,) if args.part else options
    if args.audit:
        print("Log audit only")
        audit(args.audit.read_text().splitlines(), parts)
        return
    with TemporaryDirectory(prefix="pc3461-negative-jets-") as tmp:
        folder = Path(tmp)
        files = {}
        if args.source:
            args.source.mkdir()
        for p in parts:
            text = (
                scalar(folder) if p == "scalar" else band() if p == "band" else outer()
            )
            path = (args.source or folder) / f"{p}.cpp"
            path.write_text(text)
            if not args.source:
                files[p] = folder / p
                compile_cpp(path, files[p])
        if args.source:
            return

        def verify(job):
            p, k = job
            r = run([files[p], *map(str, k)], text=True, stdout=-1)
            if r.returncode or r.stdout.split()[: 1 + len(k)] != ["PASS", *map(str, k)]:
                raise RuntimeError(
                    f"Unresolved tile {p} {k}, code {r.returncode}\n{r.stdout}"
                )
            return p + " " + r.stdout.strip()

        jobs = [(p, k) for p in parts for k in tiles(p)]

        def priority(job):
            p, k = job
            if p == "band":
                n, i, j = k
                return (abs(n - 7) + abs(i + 1) + j, 0)
            if p == "outer":
                n, i, j = k
                return (3 + j, abs(i + 2))
            return (1, 0)

        order = sorted(jobs, key=priority)
        with ThreadPoolExecutor(args.jobs) as pool:
            results = dict(zip(order, pool.map(verify, order)))
        lines = [results[job] for job in jobs]
        audit(lines, parts)
        if args.record:
            with args.record.open("x") as f:
                f.write("\n".join(lines) + "\n")


if __name__ == "__main__":
    main()
