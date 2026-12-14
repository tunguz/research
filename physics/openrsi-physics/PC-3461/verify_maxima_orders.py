"""Check the supplementary Jacobi matrix certificates in ORDER_MAXIMA.md.

python3 -B verify_maxima_orders.py 6 --jobs 4

Requires SymPy and a C++17 compiler with IEEE binary64. The original
higher-order driver and interval checker are read without modifying them.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
import hashlib
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parent
# Polynomial length, phase cuts (%), e upper bound (%), |w| bound.
SETTINGS = {
    6: (5, [48, 68, 106], 212, 11),
    8: (5, [51, 72, 106], 208, 13),
    10: (5, [52, 72, 106], 206, 15),
}
DIGEST = {
    10: "a17fa36154038383a491201c47bda8fb53aa2cb5bd9fb9471acd71994c2c8267",
    8: "8021f0cdbaf3201e50a4f36056915ee2bd6b9102fc4e26df519917c4ce2f99bb",
    6: "3df44b0791dfe2eb7ba6057bcfa11a45c3db73cd167c1368a93779a780dcad6f",
}


def replace_once(source, old, new):
    if source.count(old) != 1:
        raise ValueError(f"Expected one occurrence of {old!r}")
    return source.replace(old, new)


def generate(work, n):
    # The shared Python code assigns constants at module scope. Add a single
    # settings entry in a temporary copy before evaluating those assignments.
    driver = work / "algebra.py"
    source = (ROOT / "verify_order_higher.py").read_text()
    driver.write_text(
        replace_once(source, "settings = {", f"settings = {{\n    {n}: {SETTINGS[n]!r},")
    )
    argv = sys.argv
    try:
        sys.argv = [str(driver), str(n)]
        alg = runpy.run_path(str(driver))
    finally:
        sys.argv = argv
    assert alg["n"] == n
    alg["identities"]()
    alg["jacobi_identities"]()
    raw = (ROOT / f"verify_maxima_{n}.txt").read_bytes()
    assert hashlib.sha256(raw).hexdigest() == DIGEST[n]
    rows = raw.decode("ascii").strip().split("\n\n")
    divisor = 2 * 10**8 if n == 10 else 10**8
    data = [[alg["R"](int(token), divisor) for token in row.split()] for row in rows]
    assert len(data) == len(alg["bands"]) - 1
    assert all(len(row) == alg["mo"] * (n + 1) * (n + 4) + n for row in data)
    alg["params"](work / "parameters.inc")
    alg["generate"](work / "matrix.inc", data)
    print(f"Order {n} identities, parameter bounds and exact polynomial data passed.", flush=True)
    return 2 * len(data) - 1, Fraction(alg["K"])


# Split the slab indices modulo the number of workers. Every slab must finish
# successfully and be present exactly once in the Python coverage check.
WORKER = r"""
int main(int argc, char **argv) {
    assert(argc == 3);
    int start = std::atoi(argv[1]), stride = std::atoi(argv[2]);
    assert(0 <= start && start < stride && stride <= 256);
    assert(std::fegetround() == FE_TONEAREST);
    setup();
    for (int block = 0; block < blocks; ++block) {
        for (int i = start; i < 256; i += stride) {
            cnt = 0;
            cells.clear();
            verify(I(i / 256., (i + 1) / 256.), block);
            std::printf("%d %d %ld\n", block, i, cnt);
        }
    }
}
"""


def compile_checker(work):
    source = (ROOT / "verify_order_higher.cpp").read_text()
    # In windows away from w=0, prefer earlier X subdivision to bound
    # dependence between polynomial coefficients. Both children remain mandatory.
    source = replace_once(
        source,
        "xx = c.x.len() * 105;",
        "xx = c.x.len() * (a.w.l >= 1.0 || a.w.h <= -1.0 ? 1152. : 105.);",
    )
    # Avoid spending Clang optimization time on thousands of constant stores.
    # Only setup() receives the attribute. The interval code is unchanged.
    source = replace_once(
        source, '#include "matrix.inc"',
        '#ifdef __clang__\n__attribute__((optnone))\n#endif\n#include "matrix.inc"',
    )
    body, marker, _ = source.partition("int main() {")
    assert marker
    (work / "check.cpp").write_text(body + WORKER)
    subprocess.run(
        [
            "c++", "-std=c++17", "-O3", "-fno-fast-math", "-ffp-contract=off",
            "-Wall", "-Wextra", "-Werror", "check.cpp", "-o", "check",
        ],
        check=True,
        cwd=work,
    )


def replay(work, blocks, jobs):
    def verify(start):
        return subprocess.check_output(
            [str(work / "check"), str(start), str(jobs)], text=True, cwd=work
        ).splitlines()

    visits = {}
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for lines in pool.map(verify, range(jobs)):
            for line in lines:
                block, slab, count = map(int, line.split())
                assert (block, slab) not in visits and count > 0
                visits[block, slab] = count
    assert set(visits) == {(b, i) for b in range(blocks) for i in range(256)}
    for b in range(blocks):
        count = sum(visits[b, i] for i in range(256))
        print(f"Block {b + 1} passed on 256 slabs ({count} visits).")
    return sum(visits.values())


def main():
    if not __debug__:
        raise RuntimeError("Python assertions must be enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("order", choices=sorted(SETTINGS), type=int)
    parser.add_argument("--jobs", default=1, type=int)
    args = parser.parse_args()
    if not 1 <= args.jobs <= 256:
        parser.error("--jobs must be between 1 and 256")
    with tempfile.TemporaryDirectory(prefix="jacobi-max-") as directory:
        work = Path(directory)
        blocks, level = generate(work, args.order)
        compile_checker(work)
        count = replay(work, blocks, args.jobs)
        print(f"Order {args.order}, K = {level}. All matrix tests passed ({count} visits).")


if __name__ == "__main__":
    main()
