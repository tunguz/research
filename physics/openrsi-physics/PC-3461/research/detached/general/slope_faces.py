"""Strict derivative near the four open ends of the g>0 faces. See slope_faces.md."""

from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from halfline_vertex import compile_cpp, raw_solver
import vertex_flow


def source():
    base = vertex_flow.source(True)
    if sha256(base.encode()).hexdigest() != (
        "efb1ef7fabb479da061b4d6a1e7e6eb63fe85cd7dcff4c7533b940868ef12a5b"
    ):
        raise ValueError("Unexpected vertex solver source")
    # The polynomial flow uses F=Lp in column 4. Only use logarithms
    # and the canonical cone after L is bounded away from zero.
    return (
        base[: base.index("using V =")]
        + raw_solver()
        + "namespace raw {\n"
        + base[base.index("I square(I x)") : base.index("I reconstruct(VI s)")]
        + Path(__file__).with_suffix(".cpp").read_text()
    )


def tiles():
    for sector, first in enumerate((7, 5, 6, 5)):
        for power in range(first, 26):
            for j in range(2):
                yield sector, power, j


def verify(binary, task):
    args = [binary, *map(str, task)]
    result = run(args, text=True, stdout=-1)
    if result.returncode:
        raise RuntimeError(f"Unresolved {task}: {result.stdout}")
    words = result.stdout.split()
    record = dict(zip(words[::2], map(int, words[1::2])))
    if tuple(record[i] for i in ("sector", "power", "tile")) != task:
        raise RuntimeError(f"Wrong cover for {task}")
    if record["cells"] + 1 != 2 * (record["good"] + record["excluded"]):
        raise RuntimeError("Invalid binary subdivision")
    return record


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=3)
    options = parser.parse_args()
    counts = [Counter() for _ in range(4)]
    depth = [0] * 4
    with TemporaryDirectory() as folder:
        cpp = Path(folder) / "slope_faces.cpp"
        binary = cpp.with_suffix("")
        cpp.write_text(source())
        compile_cpp(cpp, binary)
        with ThreadPoolExecutor(max_workers=options.jobs) as pool:
            for record in pool.map(lambda task: verify(binary, task), tiles()):
                i = record["sector"]
                depth[i] = max(depth[i], record["depth"])
                counts[i].update({k: record[k] for k in ("good", "excluded", "steps")})
                counts[i]["tiles"] += 1
    for i, c in enumerate(counts):
        print("Sector", i, dict(c), "max depth", depth[i])
    print("PASS", dict(sum(counts, Counter())))


if __name__ == "__main__":
    main()
