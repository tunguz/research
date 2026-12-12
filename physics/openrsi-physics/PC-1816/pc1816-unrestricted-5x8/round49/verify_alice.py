"""Replay the common two-Alice-hub search once for all extensions."""
import argparse
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE / "alice"))
from alice import verify as alice
from ordinary import verify as ordinary
sys.path.insert(0, str(HERE / "double"))
import double


def main(workers):
    results = list(alice.generate(workers))
    alice.need([r for r, rows in results] == [1, 2], "missing hub placement")
    alice.main(workers, results)
    rows = results[1][1]
    ordinary.replay(rows, workers)
    double.verify_keys(double.generate_keys(rows, workers), workers)
    print("PASS both high directions on Alice", flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--workers", type=int, default=12)
    main(max(1, p.parse_args().workers))

