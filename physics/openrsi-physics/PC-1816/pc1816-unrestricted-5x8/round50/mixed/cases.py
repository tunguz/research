from pathlib import Path
from collections import Counter
from itertools import product
from concurrent.futures import ProcessPoolExecutor
import sys, json

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "round47" / "heavy"))
from keys import need, canonical, slots


def unpack(line, m=3):
    head, *tail = line.split(";")
    t, *nums = map(int, head.split())
    block = 0
    y = 0
    count = 0
    a = [0] * 16
    b = []
    for j in nums:
        if not j:
            b.append(block)
            block = 0
            continue
        if j & 65536 and y:
            block |= y
            continue
        v = 1 << count
        count += 1
        if j & 65536:
            y = v
        block |= v
        for i in slots(j & 65535):
            a[i] |= v
    need(len(tail) == m, "inputs")
    opts = [
        tuple(a[9] if int(u) == 1 << 30 else int(u) for u in p.split()) for p in tail
    ]
    rows = [tuple(a[3 * i : 3 * i + 3]) + opts[i] for i in range(m)]
    rows.extend((a[9], a[10 + 2 * i], a[11 + 2 * i]) for i in range(5 - m))
    return t, rows, b, y


def sub(rows):
    return [
        tuple(sorted(u for u in set(r) if not any(v != u and not v & ~u for v in r)))
        for r in rows
    ]


def simple(line, m):
    t, rows, b, y = unpack(line, m)
    rows = sub(rows)
    if t == 2:
        return None
    for v in product(*rows):
        u = v[0] | v[1] | v[2] | v[3] | v[4]
        if not any(not h & ~u for h in b):
            return None
    return raw(rows, b)


def raw(rows, b):
    word = "".join(str(i) * len(r) for i, r in enumerate(rows))
    out = sum(rows, ())
    g = sub(
        [
            tuple(
                sum(1 << i for i, p in enumerate(out) if p >> j & 1) for j in slots(h)
            )
            for h in b
        ]
    )
    return word, tuple(sorted(h for h in set(g) if h and h[0]))


def canon(k):
    return canonical(*k)


def prepare(lines, m):
    rawset = set()
    residual = []
    for line in lines:
        k = simple(line, m)
        if k:
            rawset.add(k)
        else:
            residual.append(line)
    return rawset, residual


def build(lines, m, n):
    direct = set()
    resid = []
    with ProcessPoolExecutor(n) as pool:
        tasks = [
            pool.submit(prepare, lines[i : i + 400], m)
            for i in range(0, len(lines), 400)
        ]
        for p in tasks:
            a, b = p.result()
            direct.update(a)
            resid += b
        print("Direct raw games", len(direct), "residuals", len(resid), flush=True)
        keys = set(pool.map(canon, direct, chunksize=50))
        print("Direct keys", len(keys), flush=True)
        return keys, resid


if __name__ == "__main__":
    keys, R = build(open(sys.argv[1]).readlines(), int(sys.argv[2]), 6)
    json.dump(sorted(keys), open(sys.argv[3] + ".json", "w"))
    open(sys.argv[3] + ".res", "w").writelines(R)
