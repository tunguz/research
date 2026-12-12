"""Check moment proofs on Round 45. Optional --build replaces this archive."""
import argparse
from collections import Counter
import gzip
import json
from pathlib import Path
if __package__:
    from .moments import discover, require, verify
else:
    from moments import discover, require, verify


HERE = Path(__file__).resolve().parent
DATA = HERE.parents[1] / "round45" / "runs"
ARCHIVE = HERE / "moments.json.gz"
SEARCH = ((3, 2, False), (3, 4, True), (4, 4, True), (5, 4, True))


def read(path):
    with gzip.open(path, "rt") as stream:
        return json.load(stream)


def masks():
    for source in ("sweep", "extended"):
        for i, run in enumerate(read(DATA / (source+".json.gz"))["runs"]):
            for j, sample in enumerate(run["records"]):
                yield f"{source}.{i}.{j}", sample["mask"]


def build():
    archive = {}
    for k, (key, mask) in enumerate(masks()):
        for depth, rounds, stronger in SEARCH:
            certificate = discover(mask, depth, rounds, stronger)
            if certificate is not None:
                verify(mask, certificate)
                archive[key] = certificate
                break
        if (k+1) % 500 == 0:
            print(k+1, "masks,", len(archive), "proofs", flush=True)
    raw = json.dumps(archive, separators=(",", ":"), sort_keys=True).encode()
    ARCHIVE.write_bytes(gzip.compress(raw, mtime=0))


def replay():
    archive = read(ARCHIVE)
    cases = dict(masks())
    counts = Counter()
    pins = []
    require(len(cases) == 2251, "wrong source masks")
    for key, proof in archive.items():
        used = verify(cases[key], proof)
        pins.append(len(used))
        rules = [step[4] for step in proof["steps"]]
        counts[key.split(".")[0], "line" in rules] += 1
    require(counts == Counter({("sweep", False): 599, ("sweep", True): 521,
                               ("extended", False): 430, ("extended", True): 547}),
            "archive count mismatch")
    require((min(pins), max(pins)) == (10, 61), "unexpected pin counts")
    phase = read(DATA / "ranks.json.gz")
    missed = {key for key in cases if key.split(".", 1)[1] not in phase[key.split(".")[0]]}
    require(len(missed) == 3 and missed <= set(archive), "missing phase survivors")
    print("PASS", len(archive), "moment proofs including all three rank-phase survivors")
    for source in ("sweep", "extended"):
        print(source, counts[source, False], "without line transfer,",
              counts[source, True], "with line transfer")
    print(min(pins), "to", max(pins), "pinned cells")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--build", action="store_true")
    if parser.parse_args().build:
        build()
    replay()
