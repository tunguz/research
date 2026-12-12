"""Resolve the remaining words by complete auxiliary Bob measurements."""

from cases import *
from constraints import limit_t3, preference, t3


def solve(y, g, e, cap=500):
    flat = sum(g, ())
    old = {p: sum(1 << j for j, u in enumerate(flat) if u & p) for p in (1,) + FLAT}
    masks = {**old}
    forced = 0
    rows = []
    n = 15
    for i, r in enumerate(ALL):
        row = list(r)
        for m, t in e.get(i, ()):
            v = 1 << n
            n += 1
            masks[v] = m
            row.append(v)
            if t == 1:
                forced |= v
        rows.append(tuple(row))
    spare = {p: 2 - wt(m) for p, m in masks.items()}
    b = []
    q = 0
    pure = []
    for h in g:
        b.append(((1 << len(h)) - 1) << q)
        pure.append(sum((m == 1) << (i + q) for i, m in enumerate(h)))
        q += len(h)
    refusers = set((1,) + FLAT)
    for (i, m), (v, t) in t3(y, g, e).items():
        if len(v) >= 2:
            refusers.update(p for p in rows[i][3:] if masks[p] == m)
    parted = set()
    games = set()
    fails = []
    stats = Counter()
    visited = set()

    def rec(nonx, xs, triples, pairs):
        state = (
            xs,
            nonx,
            triples,
            pairs,
            tuple(rows),
            tuple(masks.values()),
            tuple(sorted(parted)),
        )
        if state in visited:
            return
        if len(visited) > cap:
            raise RuntimeError("cap")
        visited.add(state)
        stats["nodes"] += 1
        # xs are the masks still present for X words. nonx are those still present for ordinary words.
        tests = []
        for p, v in pairs:
            tests.append((p, v))
        tests.extend(triples)
        # Build projected games including G-orthogonal variants.
        alpha = {v: m for v, m in masks.items() if v & nonx}
        split = 0
        for t in triples:
            for v in t:
                split |= v & ~1
        gi = 1 << q
        for p in alpha:
            if p == 1:
                alpha[p] |= gi << 1
            elif not p & xs:
                alpha[p] |= gi
        tests0 = b + [3 * gi]
        s = 2 + q
        for i, tt in enumerate(tests):
            tests0.append(((1 << len(tt)) - 1) << s)
            for j, h in enumerate(tt):
                for k in slots(h & (nonx if i < len(pairs) else xs)):
                    alpha[1 << k] |= 1 << (s + j)
            s += len(tt)
        marks = []
        for i, r in enumerate(rows):
            opts = {}
            for v in r:
                if v not in alpha:
                    continue
                opts.setdefault(alpha[v], v)
                if v & split & xs:
                    # If that user is G-orthogonal it needn't meet the x-triple.
                    m = alpha[v] & ((1 << (q + 2 + 2 * len(pairs))) - 1)
                    opts.setdefault(m | gi, v)
            z = {
                m: p
                for m, p in opts.items()
                if not any(t != m and not t & ~m for t in opts)
            }
            if not z:
                return
            marks.append(z)
        W = None
        for w in product(*marks):
            hit = 0
            for m in w:
                hit |= m
            if not any(not z & ~hit for z in tests0):
                W = w
                break
        if W is None:
            out = sum([list(l) for l in marks], [])
            bg = []
            for h in tests0:
                g0 = [
                    sum(1 << i for i, v in enumerate(out) if v >> j & 1)
                    for j in slots(h)
                ]
                if 0 in g0:
                    continue
                bg.append(
                    tuple(
                        sorted(
                            v
                            for v in set(g0)
                            if not any(z != v and not z & ~v for z in g0)
                        )
                    )
                )
            word = "".join(str(i) * len(t) for i, t in enumerate(marks))
            games.add((word, tuple(sorted(bg))))
            return

        def relax(W):
            # Try replacing optional outcomes by selected ones.
            for i, m in enumerate(W):
                if marks[i][m] < TAG:
                    continue
                z = 0
                for j, w in enumerate(W):
                    if i != j:
                        z |= w
                for p in rows[i][:3]:
                    if not any(not h & ~(z | alpha[p]) for h in tests0):
                        W = W[:i] + (alpha[p],) + W[i + 1 :]
                        marks[i].setdefault(alpha[p], p)
                        break
            return W

        W = relax(W)
        hit = 0
        for m in W:
            hit |= m
        uu = tuple(l[m] for l, m in zip(marks, W))
        x = 1 in uu
        # Prefer a failing word with only one extra, by restoring optional ordinary choices.
        U = sum(uu)
        extra = [i for i, v in enumerate(uu) if v >= TAG]
        if (
            not x
            and len(extra) > 1
            and any(c and not z & ~(hit | c) for z, c in zip(b, pure))
        ):
            fails.append(("hidden", U, uu))
            return
        active = [v for v in uu if v != 1 and spare[v]]
        passive = [i for i in extra if not spare[uu[i]]]
        desc = x, tuple(sorted(spare[v] for v in active)), len(passive)
        stats[desc] += 1
        # A passive extra can be required or absent. Exclude all its alternatives
        # that leave every missed group uncovered, retaining a rectangle of choices.
        poss = []
        for i in passive:
            v = uu[i]
            t = v
            for p in rows[i][3:]:
                if spare[p] or p == v:
                    continue
                if any(not z & ~(hit | masks[p]) for z in b):
                    continue
                t |= p
            poss.append((i, t))
        # A safe rectangle via common missed slots
        if len(poss) > 1:
            fixed = 0
            for z in b:
                fixed |= (z & ~hit) & -(z & ~hit)
            poss = [
                (
                    i,
                    sum(
                        p for p in rows[i][3:] if not spare[p] and not masks[p] & fixed
                    ),
                )
                for i, t in poss
            ]
        for i, t in poss:
            if t & xs or not x:
                rec(nonx & ~t, xs & ~t, triples, pairs)
        if x:
            if len(active) == 0:
                return
            if len(active) == 1:
                v = active[0]
                if v < TAG:
                    if geometry(y, g, forced=(32766 & ~xs) | v):
                        rec(nonx, xs & ~v, triples, pairs)
                else:
                    rec(nonx, xs & ~v, triples, pairs)
                return
            if len(active) == 2 and (
                all(v in refusers for v in active)
                or all(spare[v] == 1 for v in active)
                or any(v < TAG and spare[v] == 1 for v in active)
            ):
                T = (1,) + tuple(sorted(active))
                if T in triples:
                    raise RuntimeError("repeated triple")
                rec(nonx, xs, tuple(sorted(triples + (T,))), pairs)
                return
            extras = [v for v in active if v not in refusers]
            ref = [v for v in active if v in refusers]
            # One spare contact fixes a bucket member once its missing
            # column is specified. Split into two labels, as in PROOF.md.
            small = sorted(spare[v] for v in active) in ([1, 1, 1], [1, 2])
            if small or (len(extras) == 1 and sum(spare[v] for v in ref) == 2):
                divide = (
                    [v for v in extras if v not in parted and spare[v] == 1]
                    if small
                    else extras
                )
                copies = {}
                oldrows = list(rows)
                for v in divide:
                    j = next(i for i, r in enumerate(rows) if v in r)
                    h = 1 << len(masks)
                    masks[h] = masks[v]
                    spare[h] = spare[v]
                    rows[j] += (h,)
                    copies[v] = h

                def duplicate(user):
                    return user | sum(h for v, h in copies.items() if v & user)

                def update(groups):
                    return tuple(tuple(map(duplicate, r)) for r in groups)

                ext = tuple(
                    (1,) + tuple(sorted(t))
                    for t in product(
                        *((v, copies[v]) if v in copies else (v,) for v in active)
                    )
                )
                extra_parts = (set(copies) | set(copies.values())) if small else set()
                extra_parts -= parted
                parted.update(extra_parts)
                rec(
                    duplicate(nonx),
                    duplicate(xs),
                    tuple(sorted(update(triples) + ext)),
                    update(pairs),
                )
                parted.difference_update(extra_parts)
                rows[:] = oldrows
                for h in copies.values():
                    del masks[h], spare[h]
                return
        else:
            if len(active) < 2:
                return
            if len(active) == 2:
                T = tuple(sorted(active))
                if T in pairs:
                    raise RuntimeError("repeated pair")
                rec(nonx, xs, triples, tuple(sorted(pairs + (T,))))
                return
        fails.append((desc, U, uu))

    try:
        rec((1 << n) - 1, ((1 << n) - 1) ^ forced, (), ())
    except RuntimeError as exc:
        if str(exc) != "cap":
            raise
        fails.append(("cap", 0, ()))
    return games, fails, stats


def reduced(k):
    y, g, e = k
    games = set()
    fail = []
    counts = Counter()
    for t in limit_t3(y, g, e):
        t = preference(y, g, t)
        if not complete(g, t):
            continue
        game = construct(g, t)
        if game:
            games.add(game)
            continue
        a, b, c = solve(y, g, t, 5000)
        games |= a
        fail.extend(b)
        counts.update(c)
    return games, fail, counts
