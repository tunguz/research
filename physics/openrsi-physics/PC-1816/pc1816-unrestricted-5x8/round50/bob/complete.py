"""Complete the Bob cover when additional Alice answers require new inputs."""

from pathlib import Path
import sys
from functools import reduce, lru_cache
from operator import or_
from itertools import product

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "round48" / "bob"))
from enlarge import compress, relax, canonical, need

H = 3 << 30


@lru_cache(4096)
def cached(a, b):
    return relax(list(map(list, a)), b)


def full(line, stats):
    g, *opt = line.split(";")
    A, B = g.split(":")
    a = list(map(int, A.split()))
    old = reduce(or_, a)
    a = [a[i : i + 3] for i in range(0, 15, 3)]
    b = tuple(sorted(map(int, B.split())))
    need(len(opt) == 5 and len(a) == 5 and all(len(l) == 3 for l in a), "data")
    start = tuple(
        frozenset(
            (abs(int(y)) & old, bin(abs(int(y)) & ~old).count("1")) for y in row.split()
        )
        for row in opt
    )
    seen = set()
    original = reduce(or_, b) | H
    cache = {}

    # A necessary single-extra test against all choices on the four other inputs.
    def keep(i, v, h, extra, used):
        key = i, v & original
        if key not in cache:
            free = set()
            for w in product(*(a[:i] + a[i + 1 :])):
                z = reduce(or_, w)
                if any(not g & ~(z | key[1]) for g in b):
                    continue
                free.add(z & (~original | H))
            cache[key] = sorted(free, key=lambda y: (bin(y).count("1"), y))
        last = len(b) + len(extra) == 7
        common = None
        for z in cache[key]:
            z |= v
            if any(not g & ~z for g in extra):
                continue
            if len(b) + len(extra) == 8:
                return False
            r = z & (~used | H)
            if last:
                common = r if common is None else common & r
                r = common
            if bin(r).count("1") + h < 3:
                return False
        return True

    # Check the companion planes again each time a blocker is added.
    @lru_cache(8192)
    def planes(B):
        out = []
        for mark in (1 << 30, 1 << 31):
            private = [t ^ mark for t in B if t & mark and bin(t).count("1") == 3]
            if len(private) > 1:
                mask = reduce(or_, private)
                if any((v & mask) & ((v & mask) - 1) for g in a for v in g):
                    return None
                out.append(mask)
        return tuple(out)

    def walk(B, rows, top):
        masks = planes(B)
        if masks is None:
            return
        if masks:
            rows = tuple(
                frozenset(
                    (v, h)
                    for v, h in e
                    if not any((v & mask) & ((v & mask) - 1) for mask in masks)
                )
                for e in rows
            )
        used = reduce(or_, B) | H
        if len(B) > len(b):
            extra = [g for g in B if g not in b]
            rows = tuple(
                frozenset((v, h) for v, h in e if keep(i, v, h, extra, used))
                for i, e in enumerate(rows)
            )
        state = (B, rows)
        if state in seen:
            return
        seen.add(state)
        stats["nodes"] += 1
        used = reduce(or_, B) | H
        groups = compress([g + [t for t, _ in e] for g, e in zip(a, rows)], used)
        game = cached(tuple(map(tuple, groups)), B)
        if game:
            stats["games"] += 1
            yield game
            return
        # Every residual word here uses an optional extra answer.
        must = [{v & used for v in g} for g in a]
        price = 6
        for w in product(*groups):
            z = reduce(or_, w)
            if any(not t & ~z for t in B):
                continue
            pay = [i for i, t in enumerate(w) if t not in must[i]]
            if len(pay) < price:
                price = len(pay)
                best = w, pay
                if price <= 1:
                    break
        need(0 < price < 6, "original cover")
        w, pay = best
        for i in pay:
            new = list(rows)
            new[i] = frozenset((v, h) for v, h in rows[i] if v & used != w[i])
            yield from walk(B, tuple(new), top)
        if len(B) >= 8:
            return
        # A new group can reuse both marks, other old columns at most once.
        # The rest are anonymous columns with no originally selected neighbour.
        base = reduce(or_, w) & H
        choices = []
        for i, t in enumerate(w):
            required = [(v & ~used, 0) for v in a[i] if v & used == t]
            if required:
                choices.append(required[:1])
            else:
                choices.append(
                    sorted({(v & ~used, h) for v, h in rows[i] if v & used == t})
                )
        if len(B) == 7 and price == 1:
            # The same last input has to cover every remaining word
            # with this one extra answer and four selected answers.
            slot = pay[0]
            common = None
            for seq in product(*([[w[i]] if i == slot else a[i] for i in range(5)])):
                total = reduce(or_, seq)
                if any(not h & ~total for h in B):
                    continue
                total &= ~used | H
                common = total if common is None else common & total
            need(common is not None, "residual word")
            choices = [choices[slot]]
            base = common
        done = set()
        for seq in product(*choices):
            possible = base | reduce(or_, (v for v, h in seq))
            fresh = sum(h for v, h in seq)
            t = possible
            while True:
                for n in range(max(0, 3 - bin(t).count("1")), fresh + 1):
                    if (t, n) in done:
                        continue
                    done.add((t, n))
                    anon = ((1 << n) - 1) * top
                    nxt = t | anon
                    new = []
                    for e in rows:
                        allowed = set(e)
                        if n:
                            for v, h in e:
                                if h:
                                    for j in range(n):
                                        allowed.add((v | (top << j), h - 1))
                                        if h == 2:
                                            for l in range(j):
                                                allowed.add(
                                                    (v | (top << j) | (top << l), 0)
                                                )
                        new.append(frozenset(allowed))
                    yield from walk(tuple(sorted(B + (nxt,))), tuple(new), top << n)
                if not t:
                    break
                t = (t - 1) & possible

    yield from walk(b, start, 1 << 32)
