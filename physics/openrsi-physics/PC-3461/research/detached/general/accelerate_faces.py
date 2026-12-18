"""Check the finite fixed-K exclusion in accelerate_faces.md.

Only the new roots are replayed. For the unchanged vertex prerequisites
see finite_vertices.py. Use --algebra to check the cover and sources only.
"""

from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from halfline_vertex import compile_cpp, section, sub
import finite_vertices
import contact_interval
from effective_shadow import pad
import interior_faces
import interior_axis

HASH = {
    "upper": "abae54bc9b6a9b728ade479867295906615e32bd266d696535a56630a591a3f7",
    "j": "faee1b34a181408f3a5d890528738c95a4e6af098b8f06b980086aaa88c5b766",
    "g": "d0690528ab36bfa2b7ac6c978c1350d85fdc67f458ae2f7b8112fb8594697959",
    "b": "5954bec5bdd51e3847b544c3610d38ed55257135586e92a7e7b0fce31e21ff3f",
    "sector": "72f6ca6dfda1a4e94a571a9823f0dfa7b3271f537c5bd6e4f54c2d3802b66778",
    "tube": "a442d2b02c5466d0c1ced0247bcbb5e3ff027b949055078eacc7c96c8978591a",
    "warp": "13d9f0a31dd0269ef2bbd9e6a1c53f3496c8b6b78393d01db26eaa1605ec5a1d",
    "angle": "5cf3d84ae195831da8e45c7095ba57a32b7207bc5f7e4fcf30457f8be6775367",
}
# Rows, nodes, cone leaves (scalar drops), exclusions (scalar cuts), steps, max depth.
TOTALS = {
    "upper": (16, 558412, 42940, 236274, 17223263, 39),
    "j": (5, 19125, 9564, 1, 781140, 24),
    "g": (16, 68452, 26444, 7790, 6024481, 15),
    "b": (3, 2063, 1033, 0, 31683, 12),
    "sector": (57, 323563, 72976, 88834, 20868685, 34),
    "tube": (14, 353748, 74367, 102514, 19622366, 28),
    "warp": (20, 1459788, 209298, 520606, 69510246, 39),
    "angle": (16, 483250, 38717, 202916, 14108367, 32),
}


def fixed_k(s, direction):
    """Set chart derivatives and permit either orientation of a fixed-K line."""
    s = section(pad(s), "  if (ver) {\n    I weight =", "  u.h={major.r", direction)
    s = sub(
        s, "  I dK = (ver ? 2. / 512 : 2.) * g * (D + 2 * (1 - g) * P);", "  I dK = 0.;"
    )
    return sub(
        s, "double v = dP.lo(), de2 =", "double v = max(dP.lo(),(-dP).lo()), de2 ="
    )


def sector():
    # Log speeds 1 on the largest jet and -1/2 on both small jets.
    s = fixed_k(
        contact_interval.source(),
        """  if (ver) {
    I M=major - tilt*lam - shear*(rad-ref);
    u.slope=M-.5*(tilt*lam+shear*rad);
    u.dlambda=-.5*lam;
    u.drad=-.5*rad;
  } else {
    I gv=major-.5*lam-shear*(rad-ref);
    u.slope=gv-.5*(.5*lam+shear*rad);
    u.dlambda=-.5*lam;
    u.drad=-.5*rad;
  }
""",
    )
    return section(
        s,
        "  if (kv.lo() > .0439",
        "    excluded++;",
        """  if (kv.lo() > .001 || (g*g*P).lo()>.125 || g.lo()>=1 || D.lo()>4 ||
       (!ver && H.lo()>.0078125)) {
""",
    )


def tube():
    # Log speeds 1 on g and the larger of P,D, -2 on the smaller.
    s = fixed_k(
        interior_faces.source(),
        """  I M=major-tilt*lam-shear*(rad-ref);
  u.slope=M+tilt*lam-2*shear*rad;
  u.dlambda=lam;
  u.drad=-2*rad;
""",
    )
    # Keep the finite pressure and volume bounds only.
    s = sub(s, " || ((3*g).lo()>=1 && (2*(1-g)*(P-g)-D).lo()>0)", "")
    return section(
        s,
        "  if (kv.lo() > .0439",
        "    excluded++;",
        """  if (kv.lo() > .0439 || (g*g*P).lo()>.125 || g.lo()>.5 || D.lo()>4) {
""",
    )


def warp():
    # Log speeds -2 on g, 1 on both P,D, also in the two shifted charts.
    s = fixed_k(
        interior_axis.source(),
        """  I M=major-tilt*lam-shear*(rad-ref);
  u.dlambda=-2*lam;
  u.drad=rad-3*beta*lam;
  u.slope=M-2*tilt*lam+shear*u.drad;
""",
    )
    return sub(s, "double u=D.lo();", "double u=max(D.lo(),(-D).lo());")


def angle():
    s = sector()
    s = section(
        s,
        "    if (M.hi() < lo",
        "      excluded++;",
        """    if(M.hi()<lo || M.lo()>upM || Y.hi()<1./512 || g.hi()<1./512 ||
       (g+Y).hi()<1./128 || (M+Y).hi()<.25 || Y.lo()>M.hi() || g.lo()>.5) {
""",
    )
    s = sub(s, "kv.lo() > .001", "kv.lo() > 1./4096")
    s = sub(s, "n >= 8 && n <= 27", "n >= 2 && n <= 10")
    s = sub(s, "lo = ver == 1 ? 1.5 : .75;", "lo = .125;")
    s = sub(s, "16 * r, 1. / 256", "16 * r, .25")
    s = sub(s, "I st(ver == 1 ? 2. : 2.375, ver == 1 ? 1. : 2.);", "I st(2.5,4.);")
    s = sub(
        s,
        "shear = round(2.5 * pow(ref, -.382)) - 4;",
        "shear = max(0., round(2.5 * pow(ref, -.382)) - 4);",
    )
    return s


def sources():
    old = finite_vertices.sources()
    small = "I small(0x1p-25,0x1p-25)"
    j = sub(old["j"], "I small(0x1p-41,0x1p-41)", small)
    return dict(
        j=j,
        g=sub(old["g"], "expon!=40", "expon!=24"),
        b=sub(j, small, "I small(1./256,1./256)"),
        sector=sector(),
        tube=tube(),
        warp=warp(),
        angle=angle(),
        upper=sub(
            angle(), "kv.lo() > 1./4096", "kv.lo() > 7./16384 || kv.hi()<1./4096"
        ),
    )


def roots():
    return dict(
        j=finite_vertices.JET,
        g=[(2, 24, 1023, i) for i in range(16)],
        b=[("P", 0, 1536), ("D", 0, 768), ("g", 0, 768)],
        sector=[(n, p) for p in (-1, -2, 2) for n in range(8, 25 if p == 2 else 28)],
        tube=[
            (v, n, 9, *interior_faces.DATA[v][n - 2][1:], 1)
            for v in (1, 2)
            for n in range(2, 9)
        ],
        warp=[(n, p) for n in [2, 3, 4, 5, 6, 7, 8, 1, 0, -1] for p in (-2, -1)],
        angle=[(n, -v) for n in range(2, 10) for v in (1, 2)],
        upper=[(n, -v) for n in range(2, 10) for v in (1, 2)],
    )


def margins(work):
    # Degenerate root range and unchanged upper and lower entry panels.
    assert work["j"] == [
        ("P", 0, 2598),
        ("P", 2606, 6144),
        ("D", 0, 1578),
        ("D", 1586, 49152),
        ("g", 0, 1023),
    ]
    assert work["g"] == [(2, 24, 1023, i) for i in range(16)]
    assert work["b"] == [("P", 0, 1536), ("D", 0, 768), ("g", 0, 768)]
    assert sorted(work["warp"]) == [(n, p) for n in range(-1, 9) for p in (-2, -1)]
    tiny = Q(1, 2**24)
    m = Q(511, 1024)
    assert Q(1, 64) ** 4 == tiny and 2 * tiny**2 < 8 * m**3 * (1 - m) ** 2 * (1 - 2 * m)
    # Check endpoint coverage for the three sheared corner shells.
    edge = Q(1, 128)
    assert 2 * edge**2 < Q(".001")
    for v in (1, 2, 0):
        beta = (Q(109, 256) if v == 1 else Q(35, 256)) if v else Q(1)
        key = -v if v else 2
        widths = sorted(Q(1, 2**n) for n, a in work["sector"] if a == key)
        assert widths[0] <= beta * tiny and 2 * widths[-1] == edge
        assert all(2 * r == w for r, w in zip(widths, widths[1:]))
        # g<=H/beta, H<=4r, and g<=1/128.
        if v:
            assert beta * (16 if v == 1 else 32) >= 4
    interior_axis.margins()
    m = Q(3, 8)
    assert 8 * m**3 * (1 - m) ** 2 * (1 - 2 * m) == Q(675, 16384) > Q(".041")
    floor = Q(1, 512)
    assert edge - floor > Q(1, 256)
    assert floor**2 * Q(11, 4) < Q(7, 128)
    for v in (1, 2):
        assert [n for w, n, *_ in work["tube"] if v == w] == list(range(2, 9))
    for v, n, p, tilt, shear, cut, _ in work["tube"]:
        r, d = Q(1, 2 ** (n + 1)), floor / 2
        assert p == 9 and Q(1, 8) <= Q(cut) <= Q(1, 2) and min(tilt, shear) > 0
        lo, hi = Q(1, 8), Q(11, 4) if v == 1 else Q(4)
        center = Q(float((hi + lo) / 2) + tilt * float(3 * r))
        radius = Q(float((hi - lo) / 2) + tilt * float(r) + shear * float(d))
        assert center - radius == lo + Q(tilt) * 2 * r - Q(shear) * d
        assert center + radius == hi + Q(tilt) * 4 * r + Q(shear) * d
    # If Y=min(P,D), then K>=2*g*Y^2. H=Y+beta*g<=1/2.
    assert all(p in (-1, -2) for _, p in work["angle"])
    assert work["upper"] == work["angle"]
    assert 2 * floor * Q(1, 4) ** 2 == Q(1, 4096)
    # Upper angular band, split at g=1/16.
    assert 2 * floor * Q(1, 3) ** 2 > Q(7, 16384)
    assert Q(1, 3) + Q(109, 256) / 16 < Q(1, 2)
    assert 2 * Q(1, 16) * Q(1, 4) ** 2 > Q(7, 16384)
    assert Q(1, 4) + Q(109, 256) / 2 < Q(1, 2)
    for v in (1, 2):
        assert [n for n, p in work["angle"] if p == -v] == list(range(2, 10))
        assert (Q(109, 256) if v == 1 else Q(35, 256)) * (16 if v == 1 else 32) >= 4


def check(exe, args):
    p = run([exe, *map(str, args)], capture_output=True, text=True)
    if p.returncode or p.stderr:
        raise RuntimeError((exe.name, args, p.returncode, p.stdout, p.stderr))
    lines = p.stdout.splitlines()
    name = exe.name
    for i, line in enumerate(lines[:-1], 1):
        assert (
            name == "warp"
            and line.startswith("log ")
            and int(line.split()[-1]) == 25000 * i
        )
    row = lines[-1].split()
    if name in ("j", "b"):
        assert row[0] == "PASS"
        nodes, germs, steps, good, excl, depth = map(int, row[1:])
        assert good <= germs <= nodes and steps <= 128 * germs
    else:
        if name in ("sector", "warp", "angle", "upper"):
            assert row[:4] == ["power", str(args[1]), "exponent", str(args[0])]
            row = row[4:]
        if name == "tube":
            assert row[:6] == [
                "ver",
                str(args[0]),
                "n",
                str(args[1]),
                "pow",
                str(args[2]),
            ]
            row = row[6:]
        assert row[::2] == "cells good excluded steps depth".split()
        nodes, good, excl, steps, depth = map(int, row[1::2])
    assert (
        nodes == 2 * (good + excl) - 1
        and nodes > 0
        and min(good, excl, steps, depth) >= 0
    )
    return nodes, good, excl, steps, depth


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--source", choices=HASH)
    parser.add_argument("--part", choices=HASH)
    parser.add_argument("--algebra", action="store_true")
    opt = parser.parse_args()
    if not __debug__ or opt.jobs < 1:
        parser.error("Use assertions and a positive job count")
    work = roots()
    code = sources()
    assert set(work) == set(code) == set(HASH) == set(TOTALS)
    margins(work)
    for k, s in code.items():
        assert sha256(s.encode()).hexdigest() == HASH[k], k
        assert len(set(work[k])) == len(work[k])
    if opt.source:
        print(code[opt.source], end="")
        return
    print(
        "PASS cover, margins and hashes for",
        sum(map(len, work.values())),
        "roots",
        flush=True,
    )
    if opt.algebra:
        return
    names = [opt.part] if opt.part else list(work)
    with TemporaryDirectory() as folder, ThreadPoolExecutor(opt.jobs) as pool:
        for name in names:
            exe = Path(folder) / name
            src = exe.with_suffix(".cpp")
            src.write_text(code[name])
            compile_cpp(src, exe)
            rows = list(pool.map(lambda key: check(exe, key), work[name]))
            totals = (
                len(rows),
                *(sum(col) if i < 4 else max(col) for i, col in enumerate(zip(*rows))),
            )
            assert totals == TOTALS[name], (name, totals)
            print("PASS", name, *totals, flush=True)


if __name__ == "__main__":
    main()
