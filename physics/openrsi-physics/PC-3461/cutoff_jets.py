"""Replay the 11/32 extension with a positive cutoff in NEGATIVE_JETS.md."""

from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

import negative_jets as base
import trijet
from middle_flow import compile_cpp


def outer():
    s = base.outer()
    if (
        sha256(s.encode()).hexdigest()
        != "97a52d7b708b522034da0d0024a66e6218fe86a4650e8cf152abd5cca3093a9a"
    ):
        raise RuntimeError("Outer flow changed")

    def sub(a, b, n=1):
        nonlocal s
        if s.count(a) != n:
            raise ValueError(a)
        s = s.replace(a, b)

    sub("I Cc(-.4375, .0625);", "I Cc(-.3515625,.0078125);")
    sub(
        "I a1 = root(root(I(upper))), w = root(a1), alpha = w * a1;",
        """I a1=root(root(I(upper))), w=root(root(root(a1)));
      I alpha=a1*w*w*w;""",
    )
    sub(
        "I alpha = root(t);",
        """I a1=root(root(t)), c2=root(root(a1)), b=root(root(c2));
      I w=c2*b, alpha=a1*c2*b*b*b;""",
    )
    sub("A - G * G * G * alpha", "A - G * G * G * w")
    sub("J * G * G * G * .5 * alpha", "J * G * G * G * .5 * w")
    # Retain [2^-30, 2^-29] at the first index. Do not extend this box to zero.
    sub("i == -30 ? I(d, d) : I(1.5 * d, .5 * d)", "I(1.5 * d, .5 * d)")
    return s


def scalar(folder):
    s = base.scalar(folder)
    if (
        sha256(s.encode()).hexdigest()
        != "2c6585d0dc315bae9fcceec8d5a1c6cda683a125a11c60c773df90142b2b3957"
    ):
        raise RuntimeError("Scalar flow changed")
    x = "I r=root(root(I(v))),w=root(r),alpha=r*w;"
    if s.count(x) != 1:
        raise ValueError(x)
    return s.replace(x, "I r=root(root(I(v))),w=root(root(root(r))),alpha=r*w*w*w;")


def jobs():
    return [(1, n) for n in range(16)] + [
        (n, i, j)
        for n in reversed(range(6, 16))
        for i in range(-30, 1)
        for j in range(4)
    ]


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=7)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--audit", type=Path)
    mode.add_argument("--record", type=Path)
    mode.add_argument("--source", type=Path)
    args = parser.parse_args()
    keys = jobs()
    if args.audit:
        print("Log audit only")
        trijet.audit(args.audit.read_text().splitlines(), keys)
        return
    with TemporaryDirectory(prefix="pc3461-cutoff-") as temp:
        folder = Path(temp)
        files = {}
        if args.source:
            args.source.mkdir()
        for dim, s in [(2, scalar(folder)), (3, outer())]:
            p = (args.source or folder) / f"angle{dim}.cpp"
            p.write_text(s)
            if not args.source:
                files[dim] = p.with_suffix("")
                compile_cpp(p, files[dim])
        if args.source:
            return

        def check(key):
            r = run([files[len(key)], *map(str, key)], text=True, stdout=-1)
            if r.returncode or r.stdout.split()[: 1 + len(key)] != [
                "PASS",
                *map(str, key),
            ]:
                raise RuntimeError(
                    f"Failed cover {key}, exit {r.returncode}\n{r.stdout}"
                )
            return r.stdout.strip()

        # Schedule both the smallest-scale corner and the larger interior tiles early.
        def priority(key):
            if len(key) == 2:
                return (0, 0)
            n, i, j = key
            return (0, abs(i + 30)) if n == 15 else (j + 1, abs(i + 1))

        order = sorted(keys, key=priority)
        with ThreadPoolExecutor(args.jobs) as pool:
            results = dict(zip(order, pool.map(check, order)))
        lines = [results[k] for k in keys]
        trijet.audit(lines, keys)
        if args.record:
            with args.record.open("x") as f:
                f.write("\n".join(lines) + "\n")


if __name__ == "__main__":
    main()
