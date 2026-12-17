"""Fixed-curvature tangent test after an arbitrarily long finite vertex passage."""

from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

import halfline_vertex as hv
from halfline_vertex import section, sub, compile_cpp


def source():
    src = hv.exit_source()
    assert (
        sha256(src.encode()).hexdigest()
        == "f79e142888e43b761bdb9016cfb10084209892faf07830ea3302c3d3dd95e4ff"
    )
    # Finite state exclusions only.
    src = section(src, "  if (r.lo() < .1)", "  if (g.lo() >= 1", "")
    src = section(src, "  if (r.hi() <= 1", "  double maxp = p.hi()", "")
    src = sub(
        src,
        " return a+I(0,wide(h));",
        " return a+I(0,wide(h))+I(0,0x1p-600)*(I(1)+abs(b));",
    )
    src = sub(
        src,
        "  auto [r, p, l, h, j] = S;\n  auto [dr, dp, dl, dh, dj] = u.tangent();",
        """  auto T=u.tangent();
  for(auto &v:S)v=v+I(0,0x1p-600);
  for(auto &v:T)v=v+I(0,0x1p-600);
  auto [r, p, l, h, j] = S;
  auto [dr, dp, dl, dh, dj] = T;""",
    )
    src = sub(
        src,
        "corner=task;task=2;if(corner<0||corner>=8)",
        "corner=task%8;task=task/8;if(task<0||task>=16||corner<0||corner>=8)",
    )
    src = sub(src, "if(task>=0 && cone(b,c))", "if(task==2 && cone(b,c))")
    assert (
        sha256(src.encode()).hexdigest()
        == "55193aec952d3aea86a8b9194261c0735df1cb7fcca602999e58e9244f9d45af"
    )
    return src


def margins():
    # Compare S at the two axes after factoring out K.
    # log M > 10, log(25*80*576) < 20, N >= 10^7 log M.
    assert 25 * 80 * 576 < 2**21 and Q(10**7, 6) > 4 + 60001 + 3
    assert 3 * Q(1, 2) ** 2 * Q(1, 10**8) + 2 * Q(1, 10**8) < Q(1, 9) - Q(1, 10)
    assert 2 * (1 - Q(2, 5)) * Q(1, 10) - Q(1, 10**8) > Q(1, 10)
    # Scalar cut times and normalized volume at x=1/32.
    assert 2 + 48 * Q(3, 8) * 2**21 < 4 * 10**7 < 2 * 10**13
    assert Q(".49") ** 2 * Q(1, 32) ** 3 * Q(1, 2**41) ** 3 * Q("2.7") ** 100 > 1
    # A cut within 5+(2e13+2000 log M)/gamma of the exit.
    d = Q(69, 100)
    assert 3 * (Q(1, 2) - Q(1, 2**35)) - 1 > d**2
    assert 10**220 / d**10 < 2**800  # log M < 800.
    assert 5 + (2 * 10**13 + 2000 * 800) / d < 4 * 10**13
    # Exit tangent after normalizing to delta u=1 and fixing L.
    dr = Q(3, 5) + Q(2, 3) / 2
    dp = Q(3, 2) + Q(1, 3) / 2 + Q(3, 2)
    dh = Q(2, 5) + Q(1, 2) + Q(3, 2)
    assert dr < 1 and dp < 4 and dh < 3 and (dp + dh) / 3 < 3
    # Reconstruct delta G from the energy shell.
    assert (
        Q(1, 64) + 4 * (dr * Q(11, 10) + Q(11, 10) * dp) + 2 * Q(11, 10) * (dp + dh)
    ) / 6 < 10
    assert 4 * 2**600 < 2**1000


def jets(jobs):
    """Replay the P and D upper bounds with a finite proper-length guard."""
    import trijet
    import volume_cut

    for case in (0, 1):
        with TemporaryDirectory() as folder:
            d = Path(folder)
            src = volume_cut.source(6, d) if case else trijet.scalar_source(d)
            src = sub(
                src,
                "  End out;\n  for (int i = 0; i < 6; i++) {",
                "  if (!(all.a[0]<0x1p40 && e.a[0]<0x1p40)) throw Bad{};\n  End out;\n  for (int i = 0; i < 6; i++) {",
            )
            assert (
                sha256(src.encode()).hexdigest()
                == (
                    "288d253ee87760149d5a3284b1d6c7fe0c3003ea4a6c81f3bd28539b7d95ed6a",
                    "f7e92a2fa0e7a0ff3064235c920407b532f48cc6d174bcce3affd2b0192b9e22",
                )[case]
            )
            print("Jet source", case, sha256(src.encode()).hexdigest(), flush=True)
            path = d / "jet_guard.cpp"
            path.write_text(src)
            exe = path.with_suffix("")
            compile_cpp(path, exe)

            def one(index):
                proc = run(
                    [exe, str(case), str(index)],
                    check=True,
                    text=True,
                    capture_output=True,
                )
                word = proc.stdout.split()
                assert word[0] == "PASS"
                k, j, n, g, t, c, f, a, b = map(int, word[1:])
                assert (
                    (k, j) == (case, index)
                    and n == 2 * (f + a + c) - 1
                    and (case or c == 0)
                )
                return Counter(nodes=n, germs=g, steps=t, retained=c, rejected=f, raw=a)

            with ThreadPoolExecutor(jobs) as pool:
                print(
                    "PASS jets",
                    case,
                    sum(pool.map(one, range(16)), Counter()),
                    flush=True,
                )


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--source", action="store_true")
    parser.add_argument(
        "--jets", action="store_true", help="Replay only the P and D cutoffs"
    )
    options = parser.parse_args()
    if not __debug__ or options.jobs < 1:
        parser.error("Enable assertions and choose a positive worker count")
    margins()
    if options.jets:
        jets(options.jobs)
        return
    src = source()
    if options.source:
        print(src, end="")
        return
    print("Source", sha256(src.encode()).hexdigest(), flush=True)
    with TemporaryDirectory() as folder:
        cpp = Path(folder) / "test.cpp"
        exe = cpp.with_suffix("")
        cpp.write_text(src)
        compile_cpp(cpp, exe)

        def one(task):
            proc = run([exe, str(task)], text=True, capture_output=True)
            if proc.returncode:
                raise RuntimeError((task, proc.stdout, proc.stderr))
            words = proc.stdout.split()
            assert words[::2] == ["cells", "good", "excluded", "steps", "depth"]
            n, p, e, s, d = map(int, words[1::2])
            assert n == 2 * (p + e) - 1 and min(p, e, s, d) >= 0
            if task // 8 != 2:
                assert p == 0
            return Counter(nodes=n, cones=p, excluded=e, steps=s), d

        with ThreadPoolExecutor(options.jobs) as pool:
            rows = list(pool.map(one, range(128)))
        for i in range(16):
            part = rows[i * 8 : i * 8 + 8]
            print(
                "PASS", i, sum((x for x, _ in part), Counter()), max(d for _, d in part)
            )
        print(
            "PASS total",
            len(rows),
            sum((x for x, _ in rows), Counter()),
            max(d for _, d in rows),
        )


if __name__ == "__main__":
    main()
