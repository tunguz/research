"""Check the joins and audit or replay the new interval proofs in FULL_PROJECTION.md."""

from argparse import ArgumentParser
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
from subprocess import run
from sys import executable
from tempfile import TemporaryDirectory

import sympy as sp

import d_end_local
import verify_jet_separation

DIR = Path(__file__).resolve().parent
FLOW = {
    "plus_flow": "d2abb79210b35c3a4bd56228c6a5f3375f11225cd579c658e5aacbac8de66f57",
    "g_panel": "6e0c97dc01c61df330858f68c1e8e46f7499b1d5728c286efc1c3cb2366eda82",
    "d_end": "b0a4a38324c00f07a921c415cf9835682a99e295bb4b9e21910bbad4fd111e7b",
    "g_end": "798e740b4bc7a229410307bade4990433b62b07da9db8ba76d9a5c6194190725",
}
GENERATED = {
    "plus_flow": {
        "broad.cpp": "2bc250dcb006b307cf4aee310ef43131c747db07a10c647049aafbd67db5ff99",
        "fine.cpp": "4b11202f4b97d2a77176f5ff79a0f1a385b105f283a861bd4145c078a1f6464e",
    },
    "g_panel": {
        "g_panel.cpp": "40d327ec86f8088bb3977e3516c823ea090c6c01a833e6f845463ea20708eb59"
    },
    "d_end": {
        "d_end_0.cpp": "b200711f8c7da162ab97153d3e58062ae692ca0cdb7bfcae4ddb9ac8da6e5890",
        "d_end_1.cpp": "2030c372669359365f0f75c6d41cc43a8d8733404d53de82b571003ace0f1e0e",
    },
    "g_end": {
        "exit.cpp": "fd32a585e80e21aaae2132eda3f814586ac363fdbc0c473f2e7e41feecfb52d0",
        "incoming.cpp": "c6e443fa98fe446318170b45c071596a92d7ff762951bb2e205a44f24a70318c",
        "volume.cpp": "3d0af04258ab471c7505fd55f5088df19fd10261426de33d427862131f7a6ee9",
    },
}
SCALAR = {
    "plus_scalar": (
        "57eb173d44ba75c53453370fd9ec7ee46e2188a428bd99178b77eecfcf883084",
        ("plus_flow.py", "--scalar"),
    ),
    "d_end_local": (
        "27556d2c53b2c851880ce742b24020e94496f8cdc4a9ee1e823dfdecc419b55b",
        ("d_end_local.py",),
    ),
}


def joins():
    s, a, L, p, R, G = sp.symbols("sigma a L p R G")
    vg, vP, vD = s, 1 - 2 * s, s - 1
    assert sp.expand(vg + vP + vD) == 0 and 2 * vg + vP == 1
    w, alpha = s / (1 - s), 1 / (2 * s - 1)
    for scale, target in [
        (1 / (1 - s), (w, 1 - w, -1)),
        (alpha, ((1 + alpha) / 2, -1, (1 - alpha) / 2)),
    ]:
        for v, t in zip((vg, vP, vD), target):
            assert sp.cancel(scale * v - t) == 0
    H, W, N = p - 3 * a, L * p, L * a
    Z = (p**2 + p * H + H**2) / 3
    assert sp.expand(L * H * p + L * (R * p - Z) - (R * W - 3 * a * N)) == 0
    assert (
        sp.expand(
            L * H * a
            + L * (G - 1 + L / 2 - R * a)
            - (L * (G - 1 + L / 2) - R * N + a * (W - 3 * N))
        )
        == 0
    )
    Amax = Q(1, 8)
    assert 2 * Amax**2 == Q(1, 32)
    Bplus, Bminus = Amax / 8192, Amax / 2**20
    assert Bplus / Q(2, 9) < Q(1, 64) ** 2
    assert Bplus / Q(13, 8) < Q(1, 300) ** 2
    assert Bminus * 128**2 == Q(1, 512)
    assert Bminus * 16**2 == Q(1, 2**15)
    assert Q(3, 8) < Q(8, 16) - Bminus * 16**2 and Q(16, 8) == 2
    assert Q(1, 1024) < Q(1, 128) < Q(1, 16)
    assert Q(1, 8) / 2**24 == Q(1, 2**27)
    assert Q(9, 8) / 1024 < Q(1, 2**9)
    assert Q(27, 64) / 2**24 > Q(1, 2**26)
    assert Q(1, 16) + Q(27, 64) / 300 < Q(1, 8)
    # The homogeneous resonance approaches the angular endpoint from below.
    x = sp.Symbol("x", positive=True)
    t = (1 - 10 / (3 * (x + 3) * (x + 4) - 8)) / 3
    k = 8 * t**3 * (1 - t) ** 2 * (1 - 2 * t)
    assert sp.limit(k, x, sp.oo) == sp.Rational(32, 729)
    num, den = sp.cancel(sp.diff(k, x)).as_numer_denom()
    for poly in (num, den):
        assert all(c > 0 for c in sp.Poly(poly, x).all_coeffs())
    print("PASS fixed-K directions, regularized velocities and grid joins")


def call(*args):
    return run([executable, "-B", *args], cwd=DIR, check=True, stdout=-1).stdout


def checked(path, digest):
    data = path.read_bytes()
    if sha256(data).hexdigest() != digest:
        raise ValueError(f"Changed record {path.name}")
    return data


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    parser = ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument(
        "--sample", action="store_true", help="reintegrate selected new tiles"
    )
    mode.add_argument("--replay", action="store_true", help="reintegrate all new tiles")
    parser.add_argument("--jobs", type=int, default=6)
    args = parser.parse_args()
    joins()
    print(call("verify_double_wedge.py").decode().strip())
    print(call("g_end_check.py").decode().strip())
    scalar_sources = {
        "plus_scalar": verify_jet_separation.source(),
        "d_end_local": d_end_local.source(),
    }
    for name, (digest, command) in SCALAR.items():
        data = checked(DIR / (name + "_replay.txt"), digest)
        source_hash = sha256(scalar_sources[name].encode()).hexdigest()
        assert ("C++ SHA-256 " + source_hash).encode() in data.splitlines()
        if (args.sample or args.replay) and call(*command) != data:
            raise ValueError(f"Scalar mismatch for {name}")
        print(
            "PASS",
            name,
            "replayed" if args.sample or args.replay else "saved",
            digest,
            flush=True,
        )
    tiles = steps = 0
    for name, digest in FLOW.items():
        script, saved = name + ".py", DIR / (name + "_tiles.txt")
        data = checked(saved, digest)
        call(script, "--audit", saved)
        with TemporaryDirectory() as tmp:
            cpp = Path(tmp) / "cpp"
            call(script, "--source", cpp)
            actual = {
                p.name: sha256(p.read_bytes()).hexdigest() for p in cpp.glob("*.cpp")
            }
            if actual != GENERATED[name]:
                raise ValueError(f"Review changed generated C++ for {name}")
            if args.sample:
                call(script, "--jobs", str(args.jobs), "--sample", saved)
            if args.replay:
                fresh = Path(tmp) / "fresh.txt"
                call(script, "--jobs", str(args.jobs), "--record", fresh)
                if fresh.read_bytes() != data:
                    raise ValueError(f"Flow mismatch for {name}")
        lines = data.splitlines()
        offset = -2 if name == "g_end" else -5
        trials = sum(int(row.split()[offset]) for row in lines)
        tiles += len(lines)
        steps += trials
        print("PASS", name, len(lines), trials, digest, flush=True)
    assert (tiles, steps) == (2085, 34184632)
    print("Four new flow records", tiles, "tiles", steps, "trial steps")
    print("Older records audited only.")
    if args.replay:
        print(
            "Both new scalar logs and all four new flow records reproduced byte for byte."
        )
    elif args.sample:
        print("Both new scalar logs and selected new tiles reproduced.")
    else:
        print("No interval integrations in this audit.")


if __name__ == "__main__":
    main()
