"""Exact replay of the two-Alice-hub enumeration and projected games."""

import argparse, gzip, json, os, subprocess, sys
from concurrent.futures import ProcessPoolExecutor, ThreadPoolExecutor
from collections import Counter
from tempfile import TemporaryDirectory
from pathlib import Path
from simple import HERE, keys, job

sys.path.insert(0, str(HERE.parents[1] / "round44"))
import loss

need = keys.need


def compile_cpp(folder, name):
    exe = Path(folder) / name
    subprocess.run(
        [
            os.environ.get("CXX", "c++"),
            "-std=c++17",
            "-O3",
            HERE / (name + ".cpp"),
            "-o",
            exe,
        ],
        check=True,
    )
    return exe


def run(args, data=""):
    return subprocess.run(args, input=data, check=True, capture_output=True, text=True)


def generate(workers):
    with TemporaryDirectory() as folder:
        main, whole, extend, trials = [
            compile_cpp(folder, q) for q in ("merge", "whole", "extend", "trials")
        ]
        for r in (1, 2):

            def part(k):
                t = run([main, str(r), str(k), str(workers)])
                return tuple(map(int, t.stderr.split())), t.stdout

            with ThreadPoolExecutor(workers) as pool:
                results = list(pool.map(part, range(workers)))
            totals = tuple(map(sum, zip(*(c for c, s in results))))
            expected = {
                1: (
                    205535,
                    462913779,
                    7100111,
                    7100111,
                    37571639,
                    701950,
                    1481418,
                    71933628,
                    23948,
                ),
                2: (
                    525120,
                    795554953,
                    11781498,
                    11781498,
                    56703017,
                    204699,
                    4686115,
                    88367213,
                    167580,
                ),
            }
            need(
                totals[1:] == expected[r] and totals[0] == workers * totals[1],
                "partial covers",
            )
            data = "".join(s for c, s in results)
            need(data.count("\n") == totals[-1], "output lines")
            graphs = sorted(
                {line.partition(":")[0].strip() for line in data.splitlines()}
            )
            ext = run([extend], "\n".join(graphs) + "\n")
            need(
                tuple(map(int, ext.stderr.split()))
                == {1: (1033, 860), 2: (5168, 4360)}[r],
                "replacement graph signatures",
            )
            path = Path(folder) / "extra.txt"
            path.write_text(ext.stdout)
            kept = run([whole], data).stdout
            lines = run([trials, path], kept).stdout.splitlines()
            need(
                len(lines) == kept.count("\n") == {1: 19055, 2: 94692}[r],
                "eligible records",
            )
            counts = Counter()
            for line in lines:
                g, *trial = line.split(";")
                need(len(trial) == 5, "trial length")
                counts[sum(bool(t.strip()) for t in trial)] += 1
            need(
                counts
                == {1: {0: 8162, 1: 4329, 2: 6564}, 2: {0: 42623, 1: 24285, 2: 27784}}[
                    r
                ],
                "extension count",
            )
            print(
                "PASS",
                r,
                "hub inputs, graph search",
                totals[1:],
                "extension histogram",
                dict(counts),
                flush=True,
            )
            yield r, lines


def check(row):
    key, typ, value, proof = row
    m = keys.mask(key)
    if typ == "consistent":
        sys.path.insert(0, str(HERE.parent))
        import consistent

        need(
            value == "True"
            and consistent.verify(m["alice"], m["bob"], loss.forbidden(m), proof),
            "combined feasibility",
        )
        return None
    f = {"joint": loss.verify, "conditional": loss.verify_conditional}[typ]
    v = f(m["alice"], m["bob"], loss.forbidden(m), proof)
    need(str(v) == value and v > 0, "invalid bound")
    return v


def check_archive(name, expected, workers):
    with gzip.open(HERE / (name + ".json.gz"), "rt") as archive:
        rows = [json.loads(s) for s in archive]
    got = {(tuple(a), tuple(map(tuple, g))) for (a, g), *proof in rows}
    need(len(got) == len(rows) and got == expected, "archive keys")
    with ProcessPoolExecutor(workers) as pool:
        low = min(
            (v for v in pool.map(check, rows, chunksize=64) if v is not None),
            default=None,
        )
    print(
        "PASS",
        name,
        "exact certificates",
        dict(Counter(row[1] for row in rows)),
        "minimum joint/conditional bound",
        low,
        flush=True,
    )


def ternary(r, lines, workers):
    result = set()
    feasible = 0
    with ProcessPoolExecutor(workers) as pool:
        for games, n in pool.map(
            job, [lines[i : i + 200] for i in range(0, len(lines), 200)]
        ):
            feasible += n
            result.update(games)
    need(
        (feasible, len(result)) == {1: (13091, 1665), 2: (68997, 16682)}[r],
        "ternary totals",
    )
    print(
        "PASS",
        r,
        "hub inputs, ternary records and games",
        feasible,
        len(result),
        flush=True,
    )
    return result


def main(workers, sets=None):
    games = set()
    hubs = set()
    for r, lines in (generate(workers) if sets is None else sets):
        games.update(ternary(r, lines, workers))
        import hub

        hubs.update(hub.generate(r, lines))
        if r == 1:
            import regular

            with TemporaryDirectory() as folder:
                exe = compile_cpp(folder, "single")
                stream = run([exe], "\n".join(lines) + "\n").stdout.splitlines()
            need(len(stream) == 98912, "single-answer extensions")
            check_archive("one", regular.one(lines, stream, workers), workers)
            check_archive("two", regular.two(lines, stream, workers), workers)
    check_archive("ternary", games, workers)
    check_archive("hub", hubs, workers)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--workers", type=int, default=min(8, os.cpu_count() or 1))
    args = parser.parse_args()
    main(max(1, args.workers))
