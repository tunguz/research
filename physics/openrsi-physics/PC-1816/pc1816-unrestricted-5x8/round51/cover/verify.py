"""Build the exact enumeration and replay all 62 orthogonality patterns."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import argparse
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--jobs", type=int, default=6)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as temp:
        audit = Path(temp) / "audit"
        subprocess.run(
            ["c++", "-O3", "-std=c++17", str(HERE / "audit.cpp"), "-o", str(audit)],
            check=True,
        )
        subprocess.run([str(audit)], check=True)
        exe = Path(temp) / "cover"
        subprocess.run(
            ["c++", "-O3", "-std=c++17", str(HERE / "cover.cpp"), "-o", str(exe)],
            check=True,
        )

        def replay(i):
            out = subprocess.check_output([str(exe), str(i)], text=True)
            fields = list(map(int, out.split()))
            if len(fields) != 15 or fields[0] != i or fields[3] != 1 or fields[-1]:
                raise ValueError((i, fields))
            return fields

        with ThreadPoolExecutor(max_workers=args.jobs) as threads:
            rows = list(threads.map(replay, range(62)))
    counts = [sum(x) for x in zip(*rows)]
    print("Inputs used   Branches   Frame prefixes   Surviving frames")
    for i in range(1, 5):
        print(f"{i:11}", *(f"{x:15,}" for x in counts[3 * i:3 * i + 3]))
    if counts[3::3] != [62, 25391, 2103980, 387177] or counts[5::3] != [
        25391, 2103980, 387177, 0
    ]:
        raise ValueError(counts)
    print("PASS 4x4: 62/62 graphs, no cover by four finite POVMs")


if __name__ == "__main__":
    main()
