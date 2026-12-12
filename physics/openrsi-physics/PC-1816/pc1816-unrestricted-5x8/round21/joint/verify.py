"""Rebuild the word masks and a single compatible integer specialization for all settings."""
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parents[1] / "round20/supports/verify.py"
spec = spec_from_file_location("round20_supports", SOURCE)
support = module_from_spec(spec)
spec.loader.exec_module(support)


def specialize(generator):
    # 998244353 is prime; trial division and the square-root identity are cheap here.
    from math import isqrt
    p = 998244353
    if any(p % d == 0 for d in range(2, isqrt(p)+1)):
        raise ValueError("modulus is composite")
    generator.PRIME = p
    generator.IMAG = pow(3,(p-1)//4,p)
    if (generator.IMAG**2+1) % p:
        raise ValueError("wrong image of i")
    generator.SEEDS = (45791,)


def main():
    specialize(support)
    raw = support.CENSUS.read_bytes()
    if sha256(raw).hexdigest() != support.CENSUS_HASH:
        raise ValueError("census digest")
    entries = {e["ha_idx"]:e for e in json.loads(raw)["shapes"]["5x8"]["hypergraphs"]}
    with TemporaryDirectory() as tmp:
        binary = str(Path(tmp) / "common_marginal")
        subprocess.run([os.environ.get("CXX","c++"), "-O3", "-std=c++17",
                        str(HERE/"common_marginal.cpp"), "-o", binary],check=True)
        for kind, light_cap in [(1,18),(2,58),(3,13)]:
            original = support.input_for(kind, entries[kind]["tris"])
            header, body = original.split("\n",1)
            data = header.rsplit(" ",1)[0] + f" {light_cap}\n" + body
            print(f"Type {kind}",flush=True)
            subprocess.run([binary],input=data,text=True,check=True)


if __name__ == "__main__":
    main()
