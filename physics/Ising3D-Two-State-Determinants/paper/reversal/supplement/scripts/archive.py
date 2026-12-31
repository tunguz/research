"""Read the portable text data and verify SHA-256 on the uncompressed bytes."""

import hashlib
import lzma
from pathlib import Path

from scripts.onsager_reversal import RING, row_trace

BASE = Path(__file__).resolve().parents[1] / "certificates"


def check_digest(name, actual):
    records = (BASE / "SHA256SUMS").read_text(encoding="ascii").splitlines()
    if [row.split()[0] for row in records if row.split()[1] == name] != [actual]:
        raise ValueError(f"Digest mismatch for {name}, got {actual}")


def read_cofactor(q):
    name = f"cof_{q}.txt"
    data = lzma.decompress((BASE / (name + ".xz")).read_bytes())
    check_digest(name, hashlib.sha256(data).hexdigest())
    return data


def check_file(path):
    check_digest(path.name, hashlib.sha256(path.read_bytes()).hexdigest())


def load(stop=34):
    """Read a prefix of the rows, hashing the entire archive in either case."""
    walks = {}
    digest = hashlib.sha256()
    with lzma.open(BASE / "walks.txt.xz", "rb") as stream:
        def read():
            line = stream.readline()
            digest.update(line)
            return line

        for n in range(2, stop + 1, 2):
            order, size = map(int, read().split())
            if n != order or size < 0:
                raise ValueError("Invalid walk header")
            data = {}
            for _ in range(size):
                *powers, c = map(int, read().split())
                if (len(powers) != 8 or min(powers) < 0 or c == 0 or
                        sum(powers) + sum(powers[3:]) != n):
                    raise ValueError("Invalid walk term")
                data[tuple(powers)] = c
            if len(data) != size:
                raise ValueError("Duplicate walk term")
            walks[n] = RING.from_dict(data)
            del data
        while chunk := stream.read(1 << 20):
            digest.update(chunk)
    check_digest("walks.txt", digest.hexdigest())
    return walks


def compare(walks, stop):
    fresh = row_trace(stop)
    if any(walks[n] != fresh[n] for n in range(2, stop + 1, 2)):
        raise ArithmeticError("Walk archive disagrees with regeneration")
    print(f"Walk archive verified by regeneration through {stop}", flush=True)
