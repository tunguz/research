"""Small open-box regression checks. Run with python3 boxes/test_box.py."""

import os
import shlex
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path


def dense_box(length, m, n, order):
    """Keep every mask and every degree, including intermediate odd degrees."""
    sites = m * n
    edges = [((1 << i) | (1 << j)) for i in range(sites) for j in range(i)
             if abs(i // n - j // n) + abs(i % n - j % n) == 1]
    # Encode the entire polynomial as an integer in base 2**bits. Even the
    # total number of edge subsets is smaller than the base, so no carries.
    bits = length * len(edges) + (length - 1) * sites + 1
    keep = (1 << (bits * (order + 1))) - 1
    rows = [0] * (1 << sites)
    rows[0] = 1
    for layer in range(length):
        if layer:
            rows = [(p << (bits * bin(s).count("1"))) & keep for s, p in enumerate(rows)]
        for edge in edges:
            # Out-of-place, so the result is independent of update ordering.
            rows = [(p + (rows[s ^ edge] << bits)) & keep for s, p in enumerate(rows)]
    coeffs = [(rows[0] >> (bits * k)) & ((1 << bits) - 1) for k in range(order + 1)]
    if any(coeffs[1::2]):
        raise AssertionError("odd coefficient for a bipartite box")
    return coeffs[::2]


class BoxTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        work = tempfile.TemporaryDirectory()
        cls.addClassCleanup(work.cleanup)
        cls.exe = Path(work.name) / "box"
        cxx = shlex.split(os.environ.get("CXX", "c++"))
        source = Path(__file__).resolve().with_name("box.cpp")
        subprocess.run([*cxx, "-std=c++17", "-O3", "-pthread", str(source),
                        "-o", str(cls.exe)], check=True)

    def compare(self, shape, order, jobs):
        expected = dense_box(*shape, order)
        for threads in jobs:
            with self.subTest(shape=shape, order=order, jobs=threads):
                cmd = [str(self.exe), *map(str, (*shape, order, threads))]
                actual = list(map(int, subprocess.check_output(cmd, text=True).split()))
                self.assertEqual(actual, expected)

    def test_small_boxes(self):
        # All sorted shapes at each admissible cutoff through order 12.
        for order in range(2, 13, 2):
            for length in range(1, order // 2 + 2):
                for m in range(1, length + 1):
                    for n in range(1, m + 1):
                        if length + m + n <= order // 2 + 3:
                            self.compare((length, m, n), order, (1,))
        for shape, order in [((4, 3, 3), 14), ((4, 4, 3), 16), ((3, 3, 3), 20)]:
            self.compare(shape, order, (1,))

    def test_parallel_box(self):
        # 16 sites per layer are enough to activate two worker partitions.
        self.compare((4, 4, 4), 18, (1, 2))

    def test_memory_only(self):
        # Check the binomial estimate by counting degrees for every mask of
        # the largest layer at order 18. Do not invoke a compiler in this mode.
        words = 0
        for mask in range(1 << 16):
            b = bin(mask & 0xA5A5).count("1")
            w = bin(mask & 0x5A5A).count("1")
            if (b + w) % 2 == 0:
                words += sum(k >= b and k >= w and 18 - k >= b and 18 - k >= w
                             for k in range(b % 2, 19, 2))
        size = 8 * words + 4 * ((1 << 15) + 1)
        checker = Path(__file__).resolve().with_name("check.py")
        out = subprocess.check_output(
            [sys.executable, str(checker), "--order", "18", "--memory-only"],
            env={**os.environ, "CXX": "no-compiler-in-memory-only-mode"}, text=True)
        self.assertIn(f"(4, 4, 4): {size:,} bytes", out)


if __name__ == "__main__":
    unittest.main()
