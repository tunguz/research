"""Replay the finite-profile extension of the two upper stable corridors."""

from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
from subprocess import run
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT))
import verify_stable_corridor as low
import extended_strip as high

DIGESTS = {
    "lo-outer": "36fd7a69391edc353127d22c90d81fe41536ea12a36c6f6cce38deb3ce786cb8",
    "hi-outer": "0a048710e82fde3a8b65a40e714b4af32e7d38c14b7138d328ac042192ae2f47",
    "lo-inner": "efd0901d15e434a31edc42cecde9f13d355cbbc79a011731295f4af68d02e646",
    "hi-inner": "e7442cc583684a6d95caab57534e8a007a6b8f3dfe111e0debbc460340a6b800",
}


def margins():
    # Ratios log(M)/N and 1/N. All exponential comparisons have
    # at least 10^-6 N of reserve after polynomial losses.
    A = Q(".08") / (2100 * 10**6)
    B = Q(".08") / (21 * 10**18)
    slack = Q(1, 10**6)
    assert 10**16 * B + 10**5 * A + slack < Q(1, 5000)
    assert Q(1, 110) + slack < Q(1, 100)
    assert Q(2, 500) + Q(1, 400) + slack < Q(1, 110)
    assert Q(1, 500) + A + slack < Q(1, 400)
    assert Q(1, 5000) + 2 * A + slack < Q(1, 1000)
    assert Q(1, 100) + 10 * slack + 3 * A + slack < Q(1, 90)
    assert Q(1, 90) + slack < Q(1, 50)
    assert Q(1, 50) + 10 * A + slack < Q(1, 40)
    assert Q(1, 500) + Q(1, 50) + 10 * A + slack < Q(1, 40)
    assert 10 * A + slack < Q(1, 500)
    # Slack beyond all numerical cuts used by the outer program.
    eps = Q(1, 10**10)
    assert 1 - 2 * Q("1.66") * Q(".396") + 2 * Q(".396") ** 2 < 0
    assert Q(".396") ** 2 / (1 - 2 * Q(".396") ** 2) < Q(".23")
    assert Q(1, 4) / high.sqrt_up(Q(3, 8)) - Q(".303") * Q(".085") - Q(".141") * Q(
        ".0055"
    ) > Q(".37")
    for second in (False, True):
        if second:
            d = Q(81, 1024)
            M, f, p, Y, r, C, du, de, dg, dx, U, e, c, cut = map(
                Q,
                (
                    "8.9",
                    ".466",
                    9,
                    "5.79",
                    "1.8",
                    "1.022",
                    ".0055",
                    ".085",
                    ".023",
                    ".09",
                    ".063",
                    ".038",
                    "2.86",
                    "1.7",
                ),
            )
            energy = 12 * Q(1, 16) ** 3
            assert 2 * C * Y * Q(1, 16) ** 3 + eps < energy
            assert high.exp_up(2 * (e + Q(".101") * U)) + eps < Q("1.095")
            assert (Q("9.52") - M) * Q(1, 256) > eps and Q(".001") / 16 > eps
        else:
            d = Q(1, 16)
            M, f, p, Y, r, C, du, de, dg, dx, U, e, c, cut = map(
                Q,
                (
                    "9.63",
                    ".368",
                    "7.9",
                    "5.2",
                    "1.7",
                    "1.014",
                    ".0021",
                    ".048",
                    ".016",
                    ".045",
                    ".0378",
                    ".025",
                    "2.8",
                    "1.66",
                ),
            )
            assert 2 * C * Y * d**3 + eps < Q(".00260")
        z = d * d
        assert M * z + eps < U and f * d + eps < e
        assert high.exp_up(Q(".303") * e + Q(".141") * U) < C
        assert C * d**3 * p + eps < du
        assert (C * z) ** 2 * (2 * r * p / d + c) / 3 + eps < de**2
        assert r / C - Q(".303") * de > cut + eps
        assert Q(1, 3) / high.exp_up(e + Q(".4") * U) > Q(1, 3) - dg + eps
        assert (1 + z) / 3 * high.exp_up(e) < Q(1, 3) + dg - eps
        assert ((Q(1, 3) + dg) * (de + Q(".4") * du)) ** 2 + eps < dx**2 * Q(3, 16)
        # Forward estimates before and after the splice. eps covers
        # perturbations in the two energy estimates after clearing d.
        coeff = Q("8.55") if second else Q("8.65")
        early = Q("1.04") * (47 + (Q("46.8") if second else Q("36.75")) / d) + (
            0 if second else 20
        )
        late = 2 * Q("4.084") * 10 * Q("8.042") + 20
        for bound in (early, late):
            assert (bound + eps) * z / coeff < (1 if second else Q("2.2"))
            assert (bound + eps) * z * z / coeff < (
                Q(".056") if second else Q(".045")
            ) ** 2
    for t, c in (("1", "1.32"), (".25", "4.084"), (".125", "8.042")):
        v = low.exp_lower(2 * Q(t))
        assert (v + 1) / (v - 1) + eps < Q(c)
    assert (high.exp_up(Q(".25")) + 1 / low.exp_lower(Q(".25"))) / 2 + eps < Q("1.04")
    print(
        "PASS pressure, scale, quarter-cut margins and forward comparison", flush=True
    )


def inner(source):
    # Genuine regular germs through B. The intervals after B follow the
    # nearby stable state and the nearby fixed-K stable tangent instead.
    s = low.change(
        source,
        "    auto a = u.data(B, n);",
        """    auto a = u.data(B, n);
    for(T *z:{&a.r,&a.p,&a.u,&a.v,&a.w}) {
      (*z)[0].check();
      (*z)[which].check();
    }""",
    )
    return low.change(
        s,
        "    return {x[0], y[0], s[0], x[which], y[which], s[which], b};",
        """    auto pad = [](I v){return widen(v,0x1p-60);};
    return {pad(x[0]), pad(y[0]), pad(s[0]), pad(x[which]),
            pad(y[which]), pad(s[which]), up(b+0x1p-60)};""",
    )


def sources():
    return {
        "lo-outer": low.exterior(),
        "hi-outer": high.exterior(),
        "lo-inner": inner(low.inner()),
        "hi-inner": inner(high.inner()),
    }


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--source", choices=list(sources()))
    parser.add_argument("--algebra", action="store_true")
    opt = parser.parse_args()
    if not __debug__ or not 1 <= opt.jobs <= 32:
        parser.error("Enable assertions and use between one and 32 jobs")
    code = sources()
    if opt.source:
        print(code[opt.source], end="")
        return
    for key, s in code.items():
        assert sha256(s.encode()).hexdigest() == DIGESTS[key]
        print(key, sha256(s.encode()).hexdigest(), flush=True)
    margins()
    low.bounds()
    high.barriers()
    high.tangent()
    if opt.algebra:
        return
    with TemporaryDirectory() as td:
        canonical = Path(td) / "canonical.py"
        canonical.write_text(low.canonical())
        run([sys.executable, "-B", str(canonical)], check=True)
        high.potential()

        def replay(key):
            exe = Path(td) / key
            src = exe.with_suffix(".cpp")
            src.write_text(code[key])
            run([*low.FLAGS, str(src), "-o", str(exe)], check=True)
            args = [str(opt.jobs)] if "inner" in key else []
            res = run([exe, *args], capture_output=True, text=True)
            print(key, res.stdout.strip(), res.stderr.strip(), flush=True)
            res.check_returncode()

        with ThreadPoolExecutor(4) as pool:
            list(pool.map(replay, code))


if __name__ == "__main__":
    main()
