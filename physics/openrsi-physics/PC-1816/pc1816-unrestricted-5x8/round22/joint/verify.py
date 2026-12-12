"""Rebuild and refine every possible rank-two joint support at the perpendicular endpoint."""
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
STRATA = HERE.parents[1] / "round21/strata/verify.py"
spec = spec_from_file_location("round21_strata", STRATA)
strata = module_from_spec(spec)
spec.loader.exec_module(strata)


def main():
    support = strata.r20
    prime = 998244353
    from math import isqrt
    if any(prime % k == 0 for k in range(2, isqrt(prime) + 1)):
        raise ValueError("modulus is composite")
    support.PRIME = prime
    support.IMAG = pow(3, (prime - 1) // 4, prime)
    support.SEEDS = (45791,)
    if support.IMAG**2 % prime != prime - 1:
        raise ValueError("invalid reduction of i")
    raw = support.CENSUS.read_bytes()
    if sha256(raw).hexdigest() != support.CENSUS_HASH:
        raise ValueError("incorrect census")
    bases, = [r["tris"] for r in json.loads(raw)["shapes"]["5x8"]["hypergraphs"] if r["ha_idx"] == 3]
    if set(bases[0]) & set(bases[1]) != {0} or set(bases[2]) & set(bases[3]) != {1}:
        raise ValueError("incorrect repeated rays")
    triple = (0, 6, 7)
    relation, flats = strata.closure(bases, triple)
    if relation != (0, 1):
        raise ValueError("incorrect perpendicularity")
    data = strata.encode(3, bases, triple, flats, "original", None, None)
    header, body = data.split("\n", 1)
    previous = None
    expected = {13:(369147,126663,25979,1077), 12:(431643,187143,1077,9), 11:(547870,298122,9,0)}
    with TemporaryDirectory() as tmp:
        binary = str(Path(tmp) / "rank-two")
        subprocess.run([os.environ.get("CXX", "c++"), "-O3", "-std=c++17", str(HERE/"check.cpp"),
                        "-o", binary], check=True)
        for cap, counts in expected.items():
            cmd = [binary]
            stage = header.rsplit(" ", 1)[0] + f" {cap}\n" + body
            if previous is not None:
                cmd.append("--refine")
                stage += str(len(previous)) + "\n" + "\n".join(sorted(previous)) + "\n"
            replay = subprocess.run(cmd, input=stage, text=True, stdout=subprocess.PIPE, check=True)
            first, *rows = replay.stdout.splitlines()
            if tuple(map(int, first.split())) != counts:
                raise ValueError(("incorrect enumeration counts", cap, first))
            survivors = {row.strip() for row in rows}
            if len(survivors) != len(rows) or len(rows) != counts[-1]:
                raise ValueError("incomplete or duplicate plane list")
            if previous is not None and not survivors <= previous:
                raise ValueError("new plane in a refinement")
            previous = survivors
            print(f"Cap {cap}: {counts[0]:,} heavy intersections; "
                  f"{counts[2]:,} candidate groups checked, {len(rows):,} dual planes survive.", flush=True)
    if previous:
        raise ValueError("rank-two cover remains")


if __name__ == "__main__":
    main()
