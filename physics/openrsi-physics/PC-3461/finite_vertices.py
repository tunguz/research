"""Finite high-order vertex exclusions, proof in FINITE_VERTICES.md.

Default checks exact margins and saved source/output records.
--replay also rebuilds five solvers and repeats the full interval proof.
"""

from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

import g_end
from middle_flow import compile_cpp
import verify_jet_vertices
import vertex_flow

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

ROOT = Path(__file__).resolve().parent
SHA = {
    "mid": "ee4dfe86644cd6c3e0488fdd5c0ba5a77387760e785d81d51615e7d7f0bfc2fe",
    "j": "79a740bad5a8a346004ba7b6816cdc6fbcbf9065816a5e20602faaaacaa004c3",
    "finite": "127532e23a9b49db07d5458e8119083a6edb0f748d9b6bed87a5b37f3e32ac3d",
    "pd": "70e591de67aef1902c258b9df0ae8bd4277690a6f03f07959cde05f0d196e7dc",
    "g": "c6e443fa98fe446318170b45c071596a92d7ff762951bb2e205a44f24a70318c",
}
# Dominant jet and endpoints in units of 1/1024, other jets in [0,2^-41].
JET = [
    ("P", 0, 2598),
    ("P", 2606, 6144),
    ("D", 0, 1578),
    ("D", 1586, 49152),
    ("g", 0, 1023),
]


def sources():
    jets = (
        verify_jet_vertices.source()
        .replace(
            "I small(0x1p-21,0x1p-21), large((a+b)/1024.,(b-a)/1024.);",
            "I small(0x1p-41,0x1p-41), large((a+b)/2048.,(b-a)/2048.);",
        )
        .replace(
            "P.r <= .25 && g.r <= .125 && D.r <= 4",
            "P.r <= .25 && g.r <= .125 && D.r <= 2",
        )
    )
    exit_face = vertex_flow.source(True)
    # Drop the two infinite-future bounds in clip and the tapered cone tests.
    for a, b in (
        ("  if (r.lo() < .1)", "  if (g.lo() >= 1"),
        ("  if (r.hi() <= 1", "  double maxp = p.hi()"),
        ("    // The tapered rows", "    return pass(.80"),
    ):
        i = exit_face.index(a)
        exit_face = exit_face[:i] + exit_face[exit_face.index(b, i) :]
    result = {
        "j": jets + "\n",
        "finite": exit_face + "\n",
        "mid": (ROOT / "mid_cone.cpp").read_text(),
        "pd": vertex_flow.source(False),
        "g": g_end.source(0),
    }
    assert {name: sha256(s.encode()).hexdigest() for name, s in result.items()} == SHA
    return result


def margins():
    # N >= 10^18 + 10^7 log M. Slack in units of N at all such M.
    m = F(1, 10**7)
    assert F(".95") * (F(1, 4) - F(1, 10**18)) > F(1, 5)
    assert F(1, 25) - m > F(1, 30) and F(1, 25) + 2 * F(1, 30) < F(1, 6)
    assert F(1, 60) - 2 * m > F(1, 80) > F(1, 100)
    # Cauchy estimate for P_s at the terminal point of the cone.
    assert 2 * 10**6 * F(1, 10**22) ** 2 / F(1, 10**25) < F(1, 10**11)
    assert F(1, 10**11) * 10**6 < F(".01")
    # Widths of canonical variation and return to transfer variables.
    assert 2 - F(".5") * F(".01") * 2 > 1
    assert F(3, 2) * (F(".8") ** 2) / (1 - F(1, 2) * F("1.25") ** 2 / 8) < 2
    # U constraint, canonical chi and p, scaled shell state, transfer map.
    assert F("1.25") + 1 + 1 + 1 < 10 * F(".8")
    assert F(".5") * (2 * F(".5") + F(1, 6) * 10) < 2
    assert 2 * (1 + 2 + 2 + 10) < 100
    assert 2 * (2 + 2 * 100 + 2 * 100) < 1000
    assert 2 * (10**4 + 10**5) < 10**6
    # Adjoints, incoming volume and the earlier cut.
    j = F(1, 2**41)
    x = F(1, 32)
    assert F(10, 3) / (1 - x) ** 3 < 4
    assert 4 * 60 / (1 - 4 * x) < 280
    rem = 280 * x**3 / 6
    assert 2 + 2 * x + 9 * x**2 + 3 * rem < 3
    assert 1 - 2 * x - 3 * x * x >= F(1, 2)
    assert F(1, 2) - 3 * rem > F(".49")
    assert F(".49") ** 2 * x**3 * j**3 * F("2.7") ** 100 > 1
    assert F(1, 2**40) == 2 * j and 2 * j < F(1, 2**24)
    assert F(16, 3) < 6 and F(3, 16) * F(16, 3) == F(1, 48) * 48 == 1
    assert F(32, 729) < F(".043896")
    m0 = F(511, 1024)
    assert F(1, 256) ** 2 * F(1, 2048) < 8 * m0**3 * (1 - m0) ** 2 * (1 - 2 * m0)
    # Finite derivative and interval counts.
    assert 4 * 70 * 5 * 4 * x == 175
    assert 17 + x * (4 * 50 + 455 * (1 + 3 * x + 50 * x * x / 2)) < 50
    assert 1 + 3 * x + 50 * x * x / 2 < 2 and 4 * 50 + 175 * 2 < 1000
    assert 3 * (6 + 48 * x + 6 * 48 * x * x) < 25
    assert 1000 + (x * x / 2) * (280 * 2000 + 25000) < 2000
    assert (1 + 4 * x) ** 2 < 8 * 9 * x * (1 - x)
    assert 8 * 9 + 4 < 80
    assert 2 * 6 + 1 + 3 * 30 + 2 * 30 + 6 * 30 + 30 + 3 * 30 < 3000
    assert 5 * 80 + 5 * 30 < 3000
    print("PASS pressure, terminal comparison and positive initial volume margins")


def tasks():
    yield ("mid",)
    for row in JET:
        yield ("j", *row)
    for i in range(-1, 16):
        yield ("finite", i)
    for key in g_end.tiles():
        if key[0] == 0:
            yield ("g", *key[1:])
    for key in vertex_flow.tiles():
        if key[0] == 0:
            yield ("pd", *key[1:])


def audit(records):
    rows = iter(records.splitlines())
    assert next(rows) == "mid PASS potential monotonicity on 256 boxes"
    for _ in range(25):
        assert next(rows).startswith("PASS ")
    # The two entrance calculations are exact replays of existing records.
    for name, filename in (("g", "g_end_tiles.txt"), ("pd", "vertex_flow_tiles.txt")):
        original = (ROOT / filename).read_text().splitlines()
        assert [
            s[len(name) :] for s in records.splitlines() if s.startswith(name + " ")
        ] == [s[1:] for s in original if s.startswith("0 ")]
    total = 0
    keys = list(tasks())[1:]
    for key in keys:
        fields = next(rows).split()
        assert fields[: len(key)] == list(map(str, key))
        data = fields[len(key) :]
        if key[0] == "j":
            assert data.pop(0) == "PASS"
            nodes, germs, steps, drop, skip, depth = map(int, data)
            assert nodes == 2 * (drop + skip) - 1 and germs >= drop and depth <= 56
        else:
            nodes, good, drop, steps, depth = map(int, data)
            assert nodes == 2 * (drop + good) - 1 and depth <= (
                26 if key[0] == "finite" else 38
            )
            if key == ("finite", -1):
                assert good == 0
        assert min(map(int, data)) >= 0
        total += steps
    assert next(rows, None) is None
    assert len(set(keys)) == len(keys) == 294
    assert total == 28286823
    print(f"PASS {len(keys)} scalar, entrance and exit rows, {total} trial steps")


def replay(src, expected, jobs):
    with TemporaryDirectory(prefix="finite-vertices-") as directory:
        t = Path(directory)
        for name, s in src.items():
            path = t / (name + ".cpp")
            path.write_text(s)
            compile_cpp(path, t / name)

        def test(key):
            name, *args = key
            proc = run(
                [t / name, *map(str, args)], check=True, text=True, capture_output=True
            )
            if name in ("mid", "j"):
                return " ".join(map(str, key)) + " " + proc.stdout
            return (
                name
                + " "
                + " ".join(map(str, args))
                + " "
                + " ".join(proc.stdout.split()[1::2])
                + "\n"
            )

        with ThreadPoolExecutor(jobs) as pool:
            assert "".join(pool.map(test, tasks())) == expected
    print("PASS regenerated all five interval calculations")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--replay", action="store_true")
    parser.add_argument("--jobs", type=int, default=5)
    opt = parser.parse_args()
    written = (ROOT / "finite_vertices_replay.txt").read_text()
    src = sources()
    margins()
    audit(written)
    if opt.replay:
        replay(src, written, opt.jobs)
