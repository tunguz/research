"""Discrete qutrit support search.  One means positive throughout this module."""
from collections import Counter
from itertools import accumulate, combinations, product, islice
from math import prod
from threading import Timer
from time import monotonic


def validate(mask):
    for name in ("alice", "bob"):
        side = mask[name]
        if not isinstance(side, list) or not side or any(type(n) is not int or n < 3 for n in side):
            raise ValueError("each side needs a nonempty list of integers >=3")
    rows = mask["rows"]
    if not isinstance(rows, list) or len(rows) != sum(mask["alice"]) or any(
            not isinstance(s, str) or len(s) != sum(mask["bob"]) or set(s)-set("01?")
            for s in rows):
        raise ValueError("use one 01? string per Alice slot, one character per Bob slot")


def blocks(sizes):
    return [range(z-n, z) for n, z in zip(sizes, accumulate(sizes))]


def transpose(rows):
    return list(zip(*rows))


def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length()-1
        mask ^= b


def responses(rows, A, B):
    """Yield a word and one response for each surviving word on the first side.

    A,B contain global slot indices, possibly with gaps. Use the literal True
    entries, so this also finds classical rectangles forced by a partial mask.
    """
    tile = [sum(1 << j for j in b) for b in B]
    allowed = [sum(1 << j for j, v in enumerate(row) if v) for row in rows]
    for w in product(*A):
        ok = -1
        for i in w:
            ok &= allowed[i]
        if all(ok & t for t in tile):
            yield w, tuple(next(bits(ok & t)) for t in tile)


def classical(mask):
    validate(mask)
    rows = [[v == "1" for v in s] for s in mask["rows"]]
    A, B = map(blocks, (mask["alice"], mask["bob"]))
    if prod(mask["alice"]) <= prod(mask["bob"]):
        return next(responses(rows, A, B), None)
    w = next(responses(transpose(rows), B, A), None)
    return w[::-1] if w else None


def independent(u, v):
    """Two nonempty, unequal incidence masks force an invertible 2x2 minor."""
    if u and v and u != v:
        i = next(bits(u ^ v))
        j = next(bits(v if u & (1 << i) else u))
        return i, j
    return None


def gram_conflicts(R, E, groups):
    """R is Boolean. Each E[i][j] is the SAT variable for that cell."""
    for i, h in combinations(range(len(R)), 2):
        empty = None
        singles = []
        for block in groups:
            common = [j for j in block if R[i][j] and R[h][j]]
            if not common:
                empty = block
            if len(common) == 1:
                singles.append((block, common[0]))
        if empty is not None:
            for block, c in singles:
                # One missing edge per zero summand suffices.
                yield [-E[i][c], -E[h][c]] + [
                    E[h if R[i][j] else i][j] for b in (block, empty) for j in b if j != c]


def rank_conflicts(R, E, pairs=False):
    """Zero 2x2 off-diagonal block flanked by nonsingular diagonal blocks."""
    U = [sum(1 << j for j, v in enumerate(row) if v) for row in R]
    V = [sum(1 << i for i, v in enumerate(col) if v) for col in transpose(R)]
    active = sum(1 << j for j, v in enumerate(V) if v)
    for i, h in combinations(range(len(U)), 2):
        ab = independent(U[i], U[h])
        if ab is None:
            continue
        z = active & ~(U[i] | U[h])
        if not z:
            continue
        c = next(bits(z))
        for d in bits(z ^ (1 << c)):
            pq = independent(V[c], V[d])
            if pq is None:
                continue
            if pairs:
                yield i, h, c, d
                continue
            # Within each diagonal block the pivot column/row needs two
            # entries, the other needs just the nonzero diagonal entry.
            a, b = ab
            p, q = pq
            r, s = (i, h) if R[i][a] else (h, i)
            k, l = (c, d) if R[p][c] else (d, c)
            yield ([-E[r][a], E[s][a], -E[s][b], -E[p][k], E[p][l], -E[q][l]]
                   + [E[u][v] for u in (i, h) for v in (c, d)])


def local_conflicts(R, E, A, B, x, y):
    """For reduced frames only, or for a pair of active triples."""
    for a in A:
        for b in B:
            for i in a:
                z = [j for j in b if not R[i][j]]
                if len(z) > 4:
                    yield "plane", [-x[i]] + sum(([-y[j], E[i][j]] for j in z[:5]), [])
            for i, h in combinations(a, 2):
                z = [j for j in b if not R[i][j] and not R[h][j]]
                if len(z) >= 2:
                    c, d = z[:2]
                    yield "rectangle", [-x[i], -x[h], -y[c], -y[d],
                                        E[i][c], E[i][d], E[h][c], E[h][d]]


class Master:
    """All profiles for a given shape, or exactly one prescribed profile."""

    def __init__(self, mask, variable=False, pairs=False):
        from pysat.solvers import Glucose4
        validate(mask)
        if variable and (any(set(s) != {"?"} for s in mask["rows"])
                         or len(set(mask["alice"]+mask["bob"])) != 1):
            raise ValueError("variable profiles require a uniform blank template")
        self.cnf = Glucose4()
        self.n = 0
        self.counts = Counter()
        self.variable = variable
        self.pairs = pairs
        self.parallel = {}
        self.A, self.B = blocks(mask["alice"]), blocks(mask["bob"])
        self.x = [self.new() for _ in range(sum(mask["alice"]))]
        self.y = [self.new() for _ in range(sum(mask["bob"]))]
        self.E = [[self.new() for _ in self.y] for _ in self.x]
        for X, Y, act, E in [(self.A, self.B, self.x, self.E),
                             (self.B, self.A, self.y, transpose(self.E))]:
            for t, group in enumerate(X):
                for p, i in enumerate(group):
                    if not variable or p < 3:
                        self.add("slot", [act[i]])
                    else:
                        self.add("prefix", [-act[i], act[i-1]])
                        if t:
                            self.add("order", [-act[X[t-1][p]], act[i]])
                    for other in Y:
                        self.add("span", [-act[i]] + [E[i][j] for j in other])
                    for v in E[i]:
                        self.add("active", [-v, act[i]])
        for row, pattern in zip(self.E, mask["rows"]):
            for v, s in zip(row, pattern):
                if s != "?":
                    self.add("pin", [v if s == "1" else -v])

    def new(self):
        self.n += 1
        return self.n

    def add(self, tag, clause):
        self.cnf.add_clause(clause)
        self.counts[tag] += 1

    def word(self, w, flip):
        # If w stays active some setting must have no compatible active answer.
        E, Y, act = (transpose(self.E), self.A, self.y) if flip else (self.E, self.B, self.x)
        kill = [self.new() for _ in Y]
        self.add("bob_word" if flip else "alice_word", kill + [-act[i] for i in w])
        for k, group in zip(kill, Y):
            for j in group:
                self.add("kill", [-k] + [-E[i][j] for i in w])

    def decode(self):
        self.pos = {v for v in self.cnf.get_model() if v > 0}
        self.R = [[v in self.pos for v in row] for row in self.E]
        self.a, self.b = [[[i for i in t if act[i] in self.pos] for t in groups]
                          for groups, act in [(self.A, self.x), (self.B, self.y)]]
        return dict(alice=list(map(len, self.a)), bob=list(map(len, self.b)),
                    rows=["".join("1" if self.R[i][j] else "0" for t in self.b for j in t)
                          for g in self.a for i in g])

    def same_ray(self, flip, i, h):
        # One-way implication is enough. The existential Boolean can always
        # be assigned the actual parallelism relation in a realization.
        key = (flip, min(i,h), max(i,h))
        if key not in self.parallel:
            z = self.new()
            self.parallel[key] = z
            groups = self.B if flip else self.A
            if any(i in g and h in g and (self.variable or len(g) == 3) for g in groups):
                self.add("distinct", [-z])
            else:
                arcs = ((r[i], r[h]) for r in self.E) if flip else zip(self.E[i], self.E[h])
                for u, v in arcs:
                    self.add("parallel", [-z, -u, v])
                    self.add("parallel", [-z, u, -v])
        return self.parallel[key]

    def pair_clause(self, i, h, c, d):
        # Four nonzero vectors with these cross zeros cannot span two
        # independent two-planes in dimension three.
        return ([-self.x[i], -self.x[h], -self.y[c], -self.y[d],
                 self.same_ray(False, i, h), self.same_ray(True, c, d)]
                + [self.E[u][v] for u in (i, h) for v in (c, d)])

    def separate(self, batch):
        R, E = self.R, self.E
        changed = False
        for flip in (False, True):
            U, V, A, B, x, y = ((transpose(R), transpose(E), self.b, self.a, self.y, self.x)
                                 if flip else (R, E, self.a, self.b, self.x, self.y))
            if not self.variable:
                # No pruning assumption when testing a prescribed support.
                A, B = ([g for g in T if len(g) == 3] for T in (A, B))
            for tag, clause in islice(local_conflicts(U, V, A, B, x, y), batch):
                if flip and tag == "rectangle":
                    continue
                self.add(tag, clause)
                changed = True
            for clause in islice(gram_conflicts(U, V, self.A if flip else self.B), batch):
                self.add("gram", clause)
                changed = True
        for witness in islice(rank_conflicts(R, E, self.pairs), batch):
            self.add("rank", self.pair_clause(*witness) if self.pairs else witness)
            changed = True
        # Always separate classical strategies, even on geometrically bad proposals.
        flip = prod(map(len, self.a)) > prod(map(len, self.b))
        gen = responses(transpose(R), self.b, self.a) if flip else responses(R, self.a, self.b)
        for w, _ in islice(gen, batch):
            self.word(w, flip)
            changed = True
        return changed

    def block(self):
        # Ignore all auxiliary variables. The span constraints determine active slots.
        self.add("blocked", [-v if v in self.pos else v for row in self.E for v in row])

    def solve(self, seconds):
        if seconds is None:
            return self.cnf.solve()
        timer = Timer(seconds, self.cnf.interrupt)
        timer.daemon = True
        timer.start()
        try:
            return self.cnf.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
            self.cnf.clear_interrupt()


def template(m, n, cap=9):
    if min(m, n) < 1 or cap < 3 or cap > 9:
        raise ValueError("choose positive setting counts and cap from 3 through 9")
    return dict(alice=[cap]*m, bob=[cap]*n, rows=["?"*(cap*n)]*(cap*m))


def search(mask, *, variable=False, steps=100, seconds=30, batch=64,
           theory_ms=3000, directions=None, screen=False, veto=None, pairs=False):
    """Bounded lazy search. Only verified external rules can give a certified veto."""
    validate(mask)
    if variable and directions is not None:
        raise ValueError("fixed directions need a fixed profile")
    if steps < 0 or seconds < 0 or batch <= 0 or theory_ms < 0:
        raise ValueError("invalid resource budget")
    start = monotonic()
    def remaining():
        return seconds-(monotonic()-start) if seconds else None
    if not variable:
        pair = classical(mask)
        if pair:
            return dict(status="forced-classical", witness=pair)
        if veto:
            proof = veto(mask)
            if proof:
                return dict(status="certified-veto", proof=proof)
    M = Master(mask, variable, pairs)
    turns = 0
    def result(status, **extra):
        return dict(status=status, iterations=turns, clauses=dict(M.counts), **extra)
    try:
        if directions is not None:
            from realize import pinned_support
            # Fixed positive weights cannot alter any support bit.
            for row, values in zip(M.E, pinned_support(mask, directions)):
                for v, present in zip(row, values):
                    M.add("direction", [v if present else -v])
        while not steps or turns < steps:
            left = remaining()
            if left is not None and left <= 0:
                return result("unknown", reason="time limit")
            solved = M.solve(left)
            if solved is None:
                return result("unknown", reason="SAT interrupted")
            if not solved:
                return result("solver-unsat")
            turns += 1
            candidate = M.decode()
            if M.separate(batch):
                continue
            if veto:
                proof = veto(candidate)
                if proof:
                    M.add("veto", [-v if v in M.pos else v for row in M.E for v in row])
                    continue
            if screen:
                return result("screen-survivor", candidate=candidate)
            from realize import check
            left = remaining()
            if left is not None and left <= 0:
                return result("unknown", reason="time limit", candidate=candidate)
            ms = theory_ms
            if left is not None:
                ms = min(ms or 1 << 60, max(1, int(left*1000)))
            outcome = check(candidate, ms, directions=directions)
            if outcome == "sat":
                return result("solver-sat", candidate=candidate)
            if outcome != "unsat":
                return result("unknown", reason="realization undecided", candidate=candidate)
            M.block()
        return result("unknown", reason="iteration limit")
    finally:
        M.cnf.delete()

