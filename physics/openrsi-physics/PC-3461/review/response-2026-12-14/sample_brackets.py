"""Bracket the 120 stratified sample rows by the published Arb nodal test.
No private scripts are required. Use python-flint 0.6.0 with assertions on.
"""
from collections import Counter
import csv
from decimal import Decimal, getcontext
import gzip
from multiprocessing import Pool
from pathlib import Path
import random
import sys

root = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(root / 'research'))
from census_brackets import classify

getcontext().prec = 170


def check(item):
    index, row = item
    def binary(key):
        return Decimal.from_float(float(row[key]))
    p = binary("p") + binary("p_low")
    g, k = map(str, (binary("g"), binary("K")))
    n, sign = int(row["n"]), int(row["initial_sign"])
    for rad in ("1e-20", "1e-15", "1e-11"):
        r = Decimal(rad)
        try:
            low, high = (classify(g, str(p+shift), k, n) for shift in (-r, r))
        except ArithmeticError:
            continue
        if {low[0], high[0]} == {"low", "high"} and low[1] == high[1] == sign:
            return index, n, rad, sign, low[0], high[0], low[2]+high[2]
    raise AssertionError(("Unresolved table row", index))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    with gzip.open(root/'research/census_roots.csv.gz', 'rt') as f:
        rows = list(enumerate(csv.DictReader(f), 1))
    rng = random.Random(3461)
    sample = [pair for n in range(6)
              for pair in rng.sample([x for x in rows if int(x[1]['n']) == n], 20)]
    with (root/'research/census_reverse.csv').open() as f:
        def key(row):
            return tuple(float(row[k]) for k in ("K","n","g","p"))
        previous = set(map(key, csv.DictReader(f)))
        assert not previous.intersection(key(row) for _,row in sample)
    with Pool(5) as pool:
        data = pool.map(check, sample)
    print("Counts by bracket radius", dict(Counter(row[2] for row in data)))
    print("Verified Taylor steps", sum(row[-1] for row in data))
    with Path(__file__).with_name("sample_brackets.csv").open("w", newline="") as out:
        writer = csv.writer(out, lineterminator="\n")
        writer.writerow(("data_row_1based", "order", "radius", "sign", "left", "right", "steps"))
        writer.writerows(data)
