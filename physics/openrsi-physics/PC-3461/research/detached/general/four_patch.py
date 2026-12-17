"""Verify the order-four graph and its single saddle. See four_patch.md."""

from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from subprocess import Popen, PIPE, run
from tempfile import TemporaryDirectory
from threading import local

DIM = 405
WORKER = local()


def intersects(a, b):
    assert len(a) == len(b) == DIM
    assert max(abs(u - v) for u, v in zip(a, b)) <= 4


def join(a, b, axis):
    # Corner indices are binary digits in (g,k) order.
    step = 2 >> axis
    for i in range(4):
        if not i & step:
            intersects(a[i + step], b[i])
    return [b[i] if i & step else a[i] for i in range(4)]


def test(box, signs):
    g, w, k, u = box
    dg, dk, gg, kk, _ = signs
    a = -1 if g + w <= 3/16 else 1 if g >= 15/64 else 0
    b = 1 if k + u <= .75 else -1 if k >= 1.5 else 0
    assert a or (3/16 <= g and g+w <= 15/64)
    assert b or (.75 <= k and k+u <= 1.5)
    if not a and not b:
        return "saddle" if (gg, kk) == (1, -1) else None
    if b and dk == b:
        return "dk"
    if a and dg == a:
        return "dg"
    return None


def check(box):
    stats = Counter()
    links = []

    def rec(tile, depth):
        g, w, k, u = tile
        assert max(x.as_integer_ratio()[1] for x in tile) <= 2**24
        params = g+w/2, w, k+u/2, u
        worker = WORKER.process
        print(0, *(f"{x:.26f}" for x in params), file=worker.stdin, flush=True)
        data = worker.stdout.readline().split()
        if not data:
            raise RuntimeError(("worker exited", tile))
        if data[0] != "fail":
            msg = data[5 + 4*DIM:]
            data = data[:5 + 4*DIM]
            assert len(data) == 5 + 4*DIM
            signs = tuple(map(int, data[:5]))
            accept = test(tile, signs)
            if accept:
                if msg:
                    links.append(msg)
                stats[accept] += 1
                stats["nodal"] += signs[-1]
                return [tuple(map(int, data[i:i+DIM])) for i in range(5, len(data), DIM)]
            reason = "derivative"
        else:
            reason = " ".join(data[1:])
        stats["split " + reason] += 1
        if depth >= 14:
            raise RuntimeError((tile, data[:5]))
        if w*64 >= u:
            return join(rec((g,w/2,k,u), depth+1), rec((g+w/2,w/2,k,u), depth+1), 0)
        return join(rec((g,w,k,u/2), depth+1), rec((g,w,k+u/2,u/2), depth+1), 1)

    return rec(box, 0), stats, links


def fold_tile(job):
    """Check the auxiliary region for the specified fold, including a joining strip."""
    mode, i, j = job
    w = 1/(4096*mode)
    params = (i+.5)*w, w, (j+.5)/512, 1/512
    worker = WORKER.process
    print(mode, *(f"{x:.26f}" for x in params), file=worker.stdin, flush=True)
    data = worker.stdout.readline().split()
    assert len(data) == 10 + 4*DIM, (job, data[:10])
    _, dk, gg, _, count, ggg, gk, bot, top, strong = map(int, data[:10])
    assert dk == strong == -1, (job, data[:10])
    start, bottom, height = (544, 1605, 1) if mode == 1 else (1536, 12789, 2)
    if start <= i < start+32 and bottom <= j < bottom+height:
        assert ggg == gk == 1, (job, data[:10])
        if i in (start, start+31):
            assert gg == (-1 if i == start else 1)
            if j == bottom:
                assert bot == 1
        if j == bottom and i == start+16:
            assert bot == -1
        if j == bottom+height-1:
            assert top == 1
    corners = [tuple(map(int, data[i:i+DIM])) for i in range(10, len(data), DIM)]
    return corners, count


def bridge(job):
    """Continue the positive left sign down to zero with k J_k < 0."""
    k, u = job
    w = 1/65536
    params = 1552/8192+w/2, w, k+u/2, u
    worker = WORKER.process
    print(3, *(f"{x:.26f}" for x in params), file=worker.stdin, flush=True)
    data = worker.stdout.readline().split()
    if data and data[0] != "fail":
        assert len(data) == 5+4*DIM
        if data[1] == "-1":
            return [tuple(map(int, data[i:i+DIM])) for i in range(5, len(data), DIM)], 1
    assert u > 1/65536, (job, data[:5])
    lower, n = bridge((k, u/2))
    upper, m = bridge((k+u/2, u/2))
    return join(lower, upper, 1), n+m


def positive_path(pool):
    intervals = [(i/32,1/32) for i in range(128)]
    intervals += [(i/16,1/16) for i in range(64,399)]
    intervals += [(399/16, 12789/512-399/16)]
    end = 0
    for k, u in intervals:
        assert k == end and u > 0
        end += u
    assert end == 12789/512
    total = None
    count = 0
    for corners, n in pool.map(bridge, intervals):
        total = corners if total is None else join(total, corners, 1)
        count += n
    print("positive-sign path to zero, cells", count, flush=True)
    return total[1]


def fold(pool, mode, path=None):
    cols, rows = ((range(544,640),range(1600,1608)) if mode == 1
                  else (range(1536,1568),range(12789,12791)))
    jobs = ((mode,i,j) for i in cols for j in rows)
    results = pool.map(fold_tile, jobs)
    total = None
    nodes = 0
    for i in cols:
        row = None
        for j in rows:
            corners, count = next(results)
            if (mode, i, j) == (2, 1552, 12789):
                intersects(path, corners[0])
            nodes += count
            row = corners if row is None else join(row, corners, 1)
        total = row if total is None else join(total, row, 0)
    assert nodes > 0
    print("fold", mode, "verified cells", len(cols)*len(rows), "nodal", nodes, flush=True)
    return total


def link(message):
    """Verify all nodes of the independently certified saddle in the graph tube."""
    from runpy import run_path
    from flint import arb as B
    here = Path(__file__).resolve()
    base = run_path(str(here.with_name("hessian_census.cert.py")))
    rows = here.with_name("tilt_search.txt").read_text().splitlines()
    (data,) = [z.split()[1:] for z in rows if int(z.split()[0]) == 4]
    x = [B(t).mid() + B(0, B(2)**-145) for t in data]
    g, p, gr, pr, K = [a.exp() for a in x[:5]]
    assert abs(2**44*g - 3721282120575) < 1
    assert abs(2**44*4096*K - 18214744299345) < 1
    assert message[0] == "link"
    center = list(map(int, message[1:1+DIM]))
    split = message.index("right")
    left = [B(float.fromhex(y)) for y in message[1+DIM:split]]
    right = [B(float.fromhex(y)) for y in message[split+1:]]
    assert all(h > 0 for h in left + right)
    assert 0 < sum(right) < x[5] and sum(left[:-1]) < x[5]
    values = [K/(2*g*p), gr, pr, K/(2*gr*pr), x[5]-sum(left)-sum(right)]
    for j, r, steps in [(0,16,left), (2,10,right)]:
        y = base["cap"]([x[j], x[j+1], x[4]], r, 116)
        for i, u in enumerate(steps):
            values.extend(z[0] for z in y[:5])
            if i+1 < len(steps):
                for _ in range(2):
                    y = base["step"](y, u/2, 116)
    assert len(values) == DIM
    err = max(abs(a*2**24 - n) for a, n in zip(values, center))
    assert err < 4, err
    print("known saddle in the uniqueness tube, max scaled difference", err.str(6))


def verify(exe, jobs, identify):
    workers = []
    links = []

    def start():
        worker = Popen([exe], stdin=PIPE, stdout=PIPE, text=True)
        workers.append(worker)
        WORKER.process = worker

    stats = Counter()
    try:
        with ThreadPoolExecutor(jobs, initializer=start) as pool:
            aux = fold(pool, 1)
            fold(pool, 2, positive_path(pool))
            grid = ((i/512, 1/512, j/8, 1/8)
                    for i in range(80, 144) for j in range(64))
            results = pool.map(check, grid)
            total = None
            for i in range(80, 144):
                row = None
                for j in range(64):
                    corners, summary, points = next(results)
                    links.extend(points)
                    if (i,j) == (80,25):
                        intersects(aux[2], corners[0])
                    stats.update(summary)
                    row = corners if row is None else join(row, corners, 1)
                total = row if total is None else join(total, row, 0)
                if i % 8 == 7:
                    print("through g =", (i+1)/512, stats, flush=True)
            assert next(results, None) is None
    finally:
        for worker in workers:
            worker.stdin.close()
            assert worker.wait() == 0
    assert stats["nodal"] > 0 and stats["saddle"] > 0
    print("verified one saddle on the negative-sign graph, "
          "one slice merger per sign, both graphs attached", flush=True)
    if identify:
        (message,) = links
        link(message)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--link", action="store_true", help="identify the saddle from tilt_search.cert.py using python-flint")
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        exe = str(Path(tmp) / "four_patch")
        run(["c++", "-std=c++17", "-O3", "-ffp-contract=off",
             str(Path(__file__).with_suffix(".cpp")), "-o", exe], check=True)
        verify(exe, args.jobs, args.link)
