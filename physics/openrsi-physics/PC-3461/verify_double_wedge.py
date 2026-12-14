"""Check the mesh, algebra, joins and saved counts in DOUBLE_WEDGE.md."""

from fractions import Fraction as Q
from hashlib import sha256
from itertools import product
from pathlib import Path
from subprocess import run
from sys import executable
from tempfile import TemporaryDirectory

import double_wedge as flow
from verify_compact_flow import exp_bounds
from verify_ninth_flow import k
from verify_ratio_flow import model, scaled_root

DIR = Path(__file__).resolve().parent

EXPECTED = [
    "c5ed98ffca82f1d74d1d12a7d507780b351c85a4b4559bf6dc7249011d1f07f1",
    "f733e5776585e0d35ba2b081b23a22f78e5b380dd8c24af18a25883f52104ddc",
]


def td(m):
    return (1 - 2 * m) ** 2 * (1 - m) / (2 * m**3)


def bounds():
    model()
    scaled_root()
    a, b, d = Q(500, 1024), Q(509, 1024), Q(639, 1280)
    lo, hi = Q(1, 4), Q(13, 8)
    assert Q(1, 2) ** 2 > lo**2 * Q(11, 4)
    assert 10 * (1 - a) ** 2 < hi**2 < Q(27, 16) ** 2
    assert 8 * (1 - 2 * a) < 3 and 2 * (1 - a) ** 2 < 8 * a**3
    assert 2 * td(b) > Q(1, 8192)
    assert exp_bounds(Q(9, 2))[1] ** 2 < 8192
    assert exp_bounds(Q(27, 8))[1] ** 4 < 2**20
    A = 2 * b**3 * (1 - b)
    assert 4 * A**2 * 256 / Q(11, 4) > Q("5.68")
    assert Q(1, 2) * Q(11, 4) / 8192 / 256 == Q(11, 2**24)
    assert Q(1, 2) / 2**20 / 32 == Q(1, 8192) ** 2
    ks = Q(3, 8192)
    assert b < d and k(d) > ks and 1024 * d == Q("511.2")
    assert Q("5.68") * td(d) < 1
    pct = 100 * (1 - ks / Q(32, 729))
    assert Q("99.1655") < pct < Q("99.1665")
    print("PASS joins, signed bounds and strip", ks, "fraction", pct / 100)
    assert set(flow.tiles()) == {
        key
        for n, j in product(range(500, 512), range(108, 116))
        for key in ((0, 1, j, n), (1, 1, j, n, 0))
    }
    for i in (0, 1):
        s = flow.source(i)
        assert "I m((n+.5)/1024,1./2048);" in s and "I v((j-100+.5)/8,1./16);" in s
        assert "I((i + .5) / 16, 1. / 32)" in s
        assert ("i = 4; i < 23;" if i == 0 else "edge[]={23,27,31,35,41,53,196}") in s
        digest = sha256(s.encode()).hexdigest()
        assert digest == EXPECTED[i]
        print("PASS", flow.LABELS[i], digest)


RECORDS = {
    "g_vertex": "e370264585bffd373d8777dac2afd7e41b5d19001dd8d76a3a9208f32218cce7",
    "double_wedge": "c53f76c0b480c510f578c761404b410f7a08146203d77d3e2a207a6c2ecf1abb",
    "side_x": "0a6470ce0ed17a2fdced99892f63dce4c6f73fae1a5a749f2cece6d7be08a5a6",
    "far_x": "469a569dec6cab04393752f005124f2a16291a74a59ad9067b852354dde71212",
    "fifteen_small_x": "ed26b426b3dcfbf3bd5a7eb0e7a2b1df415fc015cea3842114110a7e48959800",
    "axis_zero_g": "63894ceb762a898e2cb33b54064fe090260a2ad7e35fdf2ec3bfc0a505d0d453",
    "micro_x": "d43b6a56aaf2452f47617d681f912685fc57aa214430c065f3668a0fa2737fc9",
    "vertex_flow": "e470107f9820a932059e2ad9047653354877c7def4e41bc5607bc702dfc6f69a",
}


def records():
    print("Counts only. No interval integrations in this audit.")
    nt, ns = 0, 0
    for name, digest in RECORDS.items():
        p = DIR / (name + "_tiles.txt")
        if sha256(p.read_bytes()).hexdigest() != digest:
            raise ValueError(f"Changed record {p.name}")
        lines = p.read_text().splitlines()
        if name == "double_wedge":
            flow.audit(lines)
        else:
            run(
                [executable, "-B", name + ".py", "--audit", p.name],
                cwd=DIR,
                check=True,
                stdout=-1,
            )
            # Also exercise all the guarded source generators.
            with TemporaryDirectory() as folder:
                run(
                    [executable, "-B", name + ".py", "--source", Path(folder) / "cpp"],
                    cwd=DIR,
                    check=True,
                    stdout=-1,
                )
        offset = -2 if name == "vertex_flow" else -5
        steps = sum(int(row.split()[offset]) for row in lines)
        print("PASS", name, len(lines), steps, sha256(p.read_bytes()).hexdigest())
        nt += len(lines)
        ns += steps
    assert (nt, ns) == (25074, 1478038937)
    print("Total across the eight records", nt, "tiles", ns, "trial steps")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    bounds()
    run([executable, "-B", "verify_vertex_flow.py"], check=True, cwd=DIR)
    records()
