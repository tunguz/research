"""Replay one enlarged ordinary input, with hubs in different inputs."""

import argparse
import os
from pathlib import Path
import sys
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE.parent / "alice"))
sys.path.insert(0, str(HERE.parent / "mixed"))
from augment import generate, keys
from proofs import check_keys


def replay(lines, n):
    with TemporaryDirectory() as folder:
        exe = Path(folder) / "options"
        subprocess.run(
            [
                os.environ.get("CXX", "c++"),
                "-O3",
                "-std=c++17",
                HERE / "options.cpp",
                "-o",
                exe,
            ],
            check=True,
        )
        proc = subprocess.run(
            [exe],
            input="\n".join(lines) + "\n",
            capture_output=True,
            text=True,
            check=True,
        )
    counts = list(map(int, proc.stderr.split()))
    data = proc.stdout.splitlines()
    keys.need(
        counts == [13866187, 3297283, 95613, 79484, 30734] and len(data) == counts[-1],
        "single extension counts",
    )
    print("PASS ordinary input search", counts, flush=True)
    games = generate(data, n)
    keys.need(len(games) == 4844, "ordinary keys")
    check_keys(games, n, HERE)


if __name__ == "__main__":
    sys.path.insert(0, str(HERE.parent / "alice"))
    from verify import generate as records

    parser = argparse.ArgumentParser()
    parser.add_argument("--workers", type=int, default=10)
    n = parser.parse_args().workers
    for r, lines in records(n):
        if r == 2:
            replay(lines, n)
