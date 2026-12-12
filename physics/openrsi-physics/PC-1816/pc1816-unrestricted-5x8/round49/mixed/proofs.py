"""Replay integer duals for the mixed and ordinary cases without a numerical solver."""

import gzip
import json
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "round47" / "heavy"))
sys.path.insert(0, str(HERE.parents[1] / "round44"))
from keys import mask, need
import loss

sys.path.insert(0, str(HERE.parent))
import consistent


def verify(row):
    key, typ, val, proof = row
    m = mask(key)
    if typ == "consistent":
        need(val == "positive", "consistent certificate label")
        consistent.verify(m["alice"], m["bob"], loss.forbidden(m), proof)
        return None
    method = {"joint": loss.verify, "conditional": loss.verify_conditional}[typ]
    bound = method(m["alice"], m["bob"], loss.forbidden(m), proof)
    need(bound == Fraction(val) and bound > 0, "loss bound")
    return bound


def check_keys(keys, n, folder=HERE):
    keys = set(keys)
    with gzip.open(folder / "loss.jsonl.gz", "rt") as f:
        rows = [json.loads(s) for s in f]
    got = {(tuple(a), tuple(map(tuple, g))) for (a, g), *rest in rows}
    need(len(rows) == len(keys) and got == keys, "archive keys")
    with ProcessPoolExecutor(n) as pool:
        floor = min(z for z in pool.map(verify, rows, chunksize=32) if z is not None)
    counts = Counter(row[1] for row in rows)
    print(
        "PASS",
        folder.name,
        "integer certificates",
        dict(counts),
        "minimum among loss bounds",
        floor,
        flush=True,
    )
