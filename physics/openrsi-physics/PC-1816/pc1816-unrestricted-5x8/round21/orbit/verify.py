"""Replay the exact four-parameter order-three orbit certificate."""
import gzip
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent


def main():
    with TemporaryDirectory() as tmp:
        binary = Path(tmp) / "orbit_check"
        subprocess.run([os.environ.get("CXX", "c++"), "-std=c++17", "-O3",
                        str(HERE / "check.cpp"), "-o", str(binary)], check=True)
        tape = gzip.decompress((HERE / "tree.bin.gz").read_bytes())
        subprocess.run([str(binary), str(HERE / "forms.txt")], input=tape, check=True)


if __name__ == "__main__":
    main()
