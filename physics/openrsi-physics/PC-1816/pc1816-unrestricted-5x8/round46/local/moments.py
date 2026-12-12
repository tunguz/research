"""Exact support obstructions from alternating products. See README.md."""
from itertools import combinations


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def fact(d, i, j, bit):
    return (d, i, j, bit) if i <= j else (d, j, i, bit)


def rank(i):
    return (-1, i, i, 1)


def first(bits):
    return (bits & -bits).bit_length() - 1


def entries(bits):
    while bits:
        yield first(bits)
        bits &= bits - 1


class Layout:
    def __init__(self, mask):
        a, b, R = mask["alice"], mask["bob"], mask["rows"]
        require(a and b and all(type(x) is int and x >= 1 for g in (a, b) for x in g),
                "invalid profile")
        self.n = sum(a) + sum(b)
        self.m = sum(a)
        self.rows = R
        require(len(R) == self.m and all(len(r) == sum(b) and set(r) <= {"0", "1"}
                for r in R), "not an exact mask")
        require(all("1" in r for r in R) and all("1" in r for r in zip(*R)), "inactive label")
        self.side = [0]*self.m + [1]*sum(b)
        self.groups = []
        self.home = []
        for g, size in enumerate(list(a) + list(b)):
            i = len(self.home)
            self.groups.append(range(i, i+size))
            self.home.extend([g]*size)

    def at(self, a, b, bit):
        s, i = divmod(a, self.n)
        t, j = divmod(b, self.n)
        require(s % 2 == self.side[i] and t % 2 == self.side[j], "bad layer")
        return fact(s+t, i, j, bit)


class Replay(Layout):
    """Each rule is checked in order, with no reliance on the search."""
    def __init__(self, mask):
        super().__init__(mask)
        self.known = set()
        self.pins = set()

    def need(self, value):
        d, i, j, bit = value
        require(0 <= i <= j < self.n and bit in (0, 1), "bad assertion")
        if value in self.known:
            return
        if d == -1:
            require(value == rank(i), "bad rank")
        else:
            require(d >= 0 and d % 2 == (self.side[i] ^ self.side[j]), "bad moment")
            if d == 1:
                require(self.rows[i][j-self.m] == str(bit), "incorrect support")
                self.pins.add(i*(self.n-self.m)+j-self.m)
                return
            if i == j and bit == 1:
                return
        raise ValueError("unproved premise")

    def rule(self, goal, rule):
        d, i, j, bit = goal
        name, *args = rule
        require(0 <= i <= j < self.n and bit in (0, 1)
                and (d >= 0 or goal == rank(i)), "bad conclusion")
        if name == "rank":
            # Two distinct probes kill this label. Their joint span has
            # dimension >=2, forcing rank one and ambient dimension three.
            v, w, u = args
            require(goal == rank(i), "wrong rank conclusion")
            for z in (v, w):
                self.need(fact(1, i, z, 0))
            self.need(fact(1, u, v, 0))
            self.need(fact(1, u, w, 1))
        elif name == "ray":
            x, y, h, a = args
            self.need(self.at(x, h, 0))
            self.need(self.at(y, h, 1))
            self.need(self.at(x, a, 0))
            self.need(self.at(y, a, 0))
            require(goal == rank(a % self.n), "wrong lifted rank")
        elif name in ("triple", "axis"):
            g = self.groups[self.home[i]]
            require(d == 0 and i < j and j in g and bit == 0, "wrong axis pair")
            if name == "triple":
                require(not args and len(g) == 3, "not a triple")
                for h in g:
                    self.need(rank(h))
            else:
                h, c = args
                require(h in (i, j), "wrong axis")
                self.need(rank(h))
                for k in g:
                    self.need(fact(1, k, c, int(h == k)))
        elif name == "sum":
            D, u, v, e, q, left, k, focus = args
            require(0 <= e <= D and 0 <= q < len(self.groups) and
                    0 <= u < self.n and 0 <= v < self.n and left >= 0, "bad split")
            g = self.groups[q]
            require(e % 2 == (self.side[u] ^ self.side[g.start]) and
                    (D-e) % 2 == (self.side[v] ^ self.side[g.start]), "bad parity")
            for h in g:
                if h != k:
                    self.need(fact(e, u, h, 0) if left >> h & 1
                              else fact(D-e, h, v, 0))
            if focus == 0 and bit == 0:
                require(k == -1 and goal == fact(D, u, v, 0), "bad empty sum")
            else:
                require(k in g and focus in (0, 1, 2), "bad singleton")
                terms = [(D, u, v), (e, u, k), (D-e, k, v)]
                require(goal == fact(*terms[focus], bit), "wrong singleton goal")
                if focus == 0 or bit == 0:
                    self.need(rank(k))
                if focus != 0:
                    self.need(fact(D, u, v, bit))
                if focus == 0 or bit == 0:
                    for h in (1, 2):
                        if h != focus:
                            self.need(fact(*terms[h], 1))
        elif name == "line":
            x, y, h, a, b, t = args
            self.need(self.at(x, h, 0))
            self.need(self.at(y, h, 1))
            for r in (x, y):
                for s in (a, b):
                    self.need(self.at(r, s, 0))
            self.need(self.at(a, t, bit))
            require(d >= 0 and goal == self.at(b, t, bit), "wrong incidence transfer")
        else:
            raise ValueError("unknown rule")


def verify(mask, certificate):
    """Return sufficient pin indices for an exact contradiction on active labels."""
    checker = Replay(mask)
    for step in certificate["steps"]:
        require(all(type(t) is int for t in step[:4]+step[5:]), "noninteger proof")
        goal = tuple(step[:4])
        checker.rule(goal, step[4:])
        checker.known.add(goal)
    target = certificate["goal"]
    require(len(target) == 3 and all(type(t) is int for t in target), "invalid target")
    for b in (0, 1):
        checker.need((*target, b))
    return checker.pins


class Conflict(Exception):
    pass


class Search(Layout):
    def __init__(self, mask, depth):
        super().__init__(mask)
        self.depth = depth
        self.proof = {}
        self.Z = [[0]*self.n for _ in range(depth+1)]
        self.P = [[0 if d % 2 else 1 << i for i in range(self.n)] for d in range(depth+1)]
        for i, r in enumerate(self.rows):
            for j, c in enumerate(r, self.m):
                L = self.P[1] if c == "1" else self.Z[1]
                L[i] |= 1 << j
                L[j] |= 1 << i
        self.frames = [[], []]
        for q, g in enumerate(self.groups):
            self.frames[self.side[g.start]].append((q, sum(1 << i for i in g)))

    def add(self, d, i, j, bit, rule):
        L, M = (self.P[d], self.Z[d]) if bit else (self.Z[d], self.P[d])
        if L[i] >> j & 1:
            return
        key = fact(d, i, j, bit)
        self.proof[key] = rule
        L[i] |= 1 << j
        L[j] |= 1 << i
        if M[i] >> j & 1:
            raise Conflict(key[:3])

    def axes(self):
        self.one = 0
        for i, z in enumerate(self.Z[1]):
            v = first(z)
            if v < 0:
                continue
            for w in entries(z):
                diff = self.Z[1][v] ^ self.Z[1][w]
                if diff:
                    h = first(diff)
                    if self.P[1][v] >> h & 1:
                        v, w = w, v
                    self.one |= 1 << i
                    self.proof[rank(i)] = ("rank", v, w, h)
                    break
        self.frames_direct()

    def frames_direct(self):
        for g in self.groups:
            if len(g) == 3 and all(self.one >> i & 1 for i in g):
                for i, j in combinations(g, 2):
                    self.add(0, i, j, 0, ("triple",))
            else:
                for i in g:
                    if not self.one >> i & 1:
                        continue
                    probes = self.P[1][i]
                    for h in g:
                        if h != i:
                            probes &= self.Z[1][h]
                    if probes:
                        for h in g:
                            if h != i:
                                self.add(0, i, h, 0, ("axis", i, first(probes)))

    def sums(self, d, back=False, direct=False):
        Z, P = self.Z, self.P
        side = self.side
        for e in (range(d+1) if direct else range(1, d)):
            f = d-e
            for i in range(self.n):
                frames = self.frames[side[i] ^ (e % 2)]
                domain = range(self.m, self.n) if side[i] ^ (d % 2) else range(self.m)
                for j in domain:
                    if i > j or (i == j and e > f):
                        continue
                    dead = Z[e][i] | Z[f][j]
                    alive = P[e][i] & P[f][j] & self.one
                    for q, g in frames:
                        possible = g & ~dead
                        left = g & Z[e][i]
                        if not possible:
                            self.add(d, i, j, 0, ("sum", d, i, j, e, q, left, -1, 0))
                        elif not possible & (possible-1):
                            k = first(possible)
                            if possible & alive:
                                self.add(d, i, j, 1, ("sum", d, i, j, e, q, left, k, 0))
                            if not back:
                                continue
                            pos = P[d][i] >> j & 1
                            if not pos and not ((Z[d][i] >> j & 1) and possible & self.one):
                                continue
                            if pos or P[f][j] & possible:
                                self.add(e, i, k, pos, ("sum", d, i, j, e, q, left, k, 1))
                            if pos or P[e][i] & possible:
                                self.add(f, k, j, pos, ("sum", d, i, j, e, q, left, k, 2))

    def lines(self, lift_ranks=False):
        # All lifted rays from layers -1..depth-1. Zeros and positives
        # of their mixed incidence matrix are represented as bitsets.
        n = self.n
        Z, P, ids = [], [], []
        for s in range(-1, self.depth):
            domain = range(self.m, n) if s % 2 else range(self.m)
            for i in domain:
                ids.append(s*n+i)
                zero = positive = 0
                shift = 0
                for t in range(-1, self.depth):
                    if 0 <= s+t <= self.depth:
                        zero |= self.Z[s+t][i] << shift
                        positive |= self.P[s+t][i] << shift
                    shift += n
                Z.append(zero)
                P.append(positive)
        seen = set()
        for i, x in enumerate(ids):
            for j in range(i):
                common = Z[i] & Z[j]
                if not common or (not lift_ranks and not common & (common-1)):
                    continue
                h = Z[i] & P[j]
                k = Z[j] & P[i]
                if not (h or k):
                    continue
                pair = (x, ids[j], first(h)-n) if h else (ids[j], x, first(k)-n)
                if lift_ranks:
                    for v in entries(common):
                        r = v % n
                        if not (self.one >> r & 1):
                            self.one |= 1 << r
                            self.proof[rank(r)] = ("ray", *pair, v-n)
                root = first(common)-n
                for v in entries(common & (common-1)):
                    other = v-n
                    if (root, other) in seen:
                        continue
                    seen.add((root, other))
                    for a, b in ((root, other), (other, root)):
                        s, u = divmod(a, n)
                        t, w = divmod(b, n)
                        for z in range(-1, self.depth):
                            if not (0 <= s+z <= self.depth and 0 <= t+z <= self.depth):
                                continue
                            for bit, table in enumerate((self.Z, self.P)):
                                changed = table[s+z][u] & ~table[t+z][w]
                                for r in entries(changed):
                                    self.add(t+z, w, r, bit, ("line", *pair, a, b, z*n+r))

    def certificate(self, mask, target):
        # Collect precisely the dependencies of the contradiction.
        checker = Replay(mask)
        need = checker.need
        proof = []
        def use(key):
            if key not in checker.known and key in self.proof:
                rule = self.proof[key]
                checker.rule(key, rule)
                checker.known.add(key)
                proof.append([*key, *rule])
            need(key)
        checker.need = use
        for bit in (0, 1):
            use((*target, bit))
        return {"goal": list(target), "steps": proof}


def discover(mask, depth=3, rounds=2, strengthen=False):
    """Search for a support contradiction. None means undecided."""
    require(type(depth) is int and depth >= 1 and type(rounds) is int and rounds >= 1,
            "positive depth and rounds required")
    s = Search(mask, depth)
    try:
        s.axes()
        for r in range(rounds):
            before = len(s.proof)
            if strengthen and r:
                s.frames_direct()
            for d in range(0 if strengthen and r else 2, depth+1):
                s.sums(d, back=r > 0, direct=strengthen and r > 0)
            s.lines(lift_ranks=strengthen)
            if before == len(s.proof):
                break
    except Conflict as err:
        return s.certificate(mask, err.args[0])
    return None
