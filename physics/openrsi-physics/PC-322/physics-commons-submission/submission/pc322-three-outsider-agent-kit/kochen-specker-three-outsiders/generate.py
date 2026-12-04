"""Regenerate the two coloring lists. The independent verifier needs neither PySAT nor a network."""
import hashlib
import json
import sys
from pathlib import Path
from urllib.request import urlopen

from pysat.solvers import Solver

from verify import HERE, anchored_hosts, base_rays, clauses, frames, require, transform, verify

SEED_URL = ("https://raw.githubusercontent.com/gawakkyu0603-bit/physics/"
            "652bed2543b5dbb5fe497d2faaa3afa05ea758ab/"
            "OpenRSI-Physics/physics-commons-pc322/pair-30.json")
SEED_SHA256 = "58db600eefbfc213c536412b8ba3fa2c289a5c431afc9df22bf931fbe69c8e70"

def generate(host, seed):
    # Column numbers in the published file are 1-based; our JSON uses 0-based ray indices.
    source_base = seed["rays"][:49]
    index = {v: i for i, v in enumerate(host)}
    candidate_cuts = set()
    for frame in frames():
        remap = [index[transform(v, frame)] for v in source_base]
        for row in seed["cuts"]:
            candidate_cuts.add(tuple(sorted(remap[j-1] for j in row["exclude"] if j <= 49)))

    # Boolean variable i+1 means "present" and i+53 means "colored 1".
    edges, triads = clauses(host)
    cuts = []
    with Solver(name="g4") as color:
        for edge in edges:
            color.add_clause([-(53 + i) for i in edge])
        for triad in triads:
            color.add_clause([-(1 + i) for i in triad] + [53 + i for i in triad])
        for missing in sorted(candidate_cuts, key=lambda m: (len(m), m)):
            assumptions = [i+1 if i not in missing else -(i+1) for i in range(len(host))]
            if color.solve(assumptions=assumptions):
                model = set(color.get_model())
                ones = [i for i in range(len(host)) if i not in missing and i+53 in model]
                cuts.append([list(missing), ones])
    return dict(host=host, limit=30, forced=[49, 50, 51], cuts=cuts)

def main():
    if len(sys.argv) > 2:
        raise SystemExit("Usage: python generate.py [path-to-published-pair-30.json]")
    if len(sys.argv) == 2:
        source = Path(sys.argv[1]).read_bytes()
    else:
        with urlopen(SEED_URL, timeout=30) as response:
            source = response.read()
    require(hashlib.sha256(source).hexdigest() == SEED_SHA256, "Unexpected seed checksum")
    seed = json.loads(source)
    for i, exterior in enumerate(anchored_hosts(), 1):
        host = base_rays() + list(exterior)
        cert = generate(host, seed)
        verify(host, cert)
        (HERE / f"host-{i}.json").write_text(json.dumps(cert, separators=(",", ":")) + "\n")

if __name__ == "__main__":
    main()
