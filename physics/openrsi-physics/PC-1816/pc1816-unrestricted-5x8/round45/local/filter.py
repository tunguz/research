"""Exact obstructions for *reduced*, active qutrit profiles. See README.md."""
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "round44"))
from phases import Table, add
from loss import indices, require


@lru_cache(None)
def families(n):
    """Every possible set of single-probe supports for a reduced n-frame.

    For n=5 the nonsingleton case is specified by disjoint pairs of
    parallel nonzero Naimark columns. No vectors or tolerances are used.
    """
    require(3 <= n <= 5, "unsupported local size")
    probes = range(1, 1 << n)
    if n == 3:
        return (frozenset(probes),)
    slots = tuple(1 << i for i in range(n))
    weight = lambda s: bin(s).count("1")
    if n == 4:
        return tuple(frozenset(s for s in probes if weight(s & ~axis) != 1)
                     for axis in (0,) + slots)
    out = [frozenset(s for s in probes if s == axis or weight(s & ~axis) >= 3)
           for axis in slots]
    pairs = tuple(a | b for a, b in combinations(slots, 2))
    for k in range(3):
        for parallel in combinations(pairs, k):
            if k == 2 and parallel[0] & parallel[1]:
                continue
            out.append(frozenset(s for s in probes if
                s in parallel or weight(s) >= 4 or
                (weight(s) == 3 and not any(s & p == p for p in parallel))))
    return tuple(out)


def tables_for(mask):
    a, b, rows = mask["alice"], mask["bob"], mask["rows"]
    require(a and b and all(type(x) is int and 3 <= x <= 9
                            for side in (a, b) for x in side), "bad profile")
    require(len(rows) == sum(a) and all(len(r) == sum(b) and
            set(r) <= {"0", "1"} for r in rows), "need exact support")
    return [Local(mask, f) for f in (0, 1)]


class Local(Table):
    def __init__(self, mask, flip):
        super().__init__(mask, flip)
        self.inputs = indices(mask["bob" if flip else "alice"])
        self.row_group = [i for i, g in enumerate(self.inputs) for _ in g]

    def probe(self, g, c):
        return sum(1 << j for j, i in enumerate(g) if self.R[i][c] == "1")

    def incompatible(self):
        for x, g in enumerate(self.inputs):
            if len(g) > 5:
                continue
            alive = families(len(g))
            used = []
            for c in range(len(self.C)):
                code = self.probe(g, c)
                left = [family for family in alive if code in family]
                if len(left) != len(alive):
                    used.append(c)
                if not left:
                    for v in used[:]:
                        if not any(all(self.probe(g, d) in fam for d in used if d != v)
                                   for fam in families(len(g))):
                            used.remove(v)
                    return ["frame", self.flip, x, *used]
                alive = left

    def axis_witness(self, i, h):
        """Show i,h are the same axis, orthogonal to all companions."""
        G, H = (self.inputs[self.row_group[j]] for j in (i, h))
        if G == H:
            return None
        pins = set()
        for r, g in ((i, G), (h, H)):
            if len(g) > 3:
                # I = sum a_j a_j^*. Applying to this probe shows it
                # is proportional to a_r and kills every companion.
                z = next((c for c, col in enumerate(self.C)
                          if all((col[j] == "1") == (j == r) for j in g)), None)
                if z is None:
                    return None
                pins.update(self.cell(j, z) for j in g)
        common = [c for c, col in enumerate(self.C) if col[i] == col[h] == "0"]
        for c, d in combinations(common, 2):
            t = next((r for r, (x, y) in enumerate(zip(self.C[c], self.C[d]))
                      if x != y), None)
            if t is None:
                continue
            pins.update(self.cell(r, z) for r in (i, h, t) for z in (c, d))
            return pins
        return None

    def axes(self):
        for i, h in combinations(range(len(self.R)), 2):
            if self.R[i] != self.R[h] or not self.axis_witness(i, h):
                continue
            G, H = (self.inputs[self.row_group[r]] for r in (i, h))
            for c, col in enumerate(self.C):
                w = next((r for r in (*G, *H) if r not in (i, h) and col[r] == "1"),
                         None)
                if w is None:
                    continue
                for u, v in product(G, H):
                    if u != i and v != h and col[u] == col[v] == "0" and self.R[u] != self.R[v]:
                        return ["axis", self.flip, i, h, u, v, w, c]

    def check_axis(self, test):
        _, _, i, h, u, v, w, c = test
        pins = self.axis_witness(i, h)
        require(pins, "unproved shared axis")
        G, H = (self.inputs[self.row_group[r]] for r in (i, h))
        require(u in G and v in H and w in (*G, *H)
                and not {i, h}.intersection((u, v, w)), "wrong companions")
        t = next((z for z, (x, y) in enumerate(zip(self.R[u], self.R[v]))
                  if x != y), None)
        require(t is not None, "unproved companion independence")
        require(self.C[c][u] == self.C[c][v] == "0" and self.C[c][w] == "1",
                "no probe contradiction")
        pins.update(self.cell(r, t) for r in (u, v))
        pins.update(self.cell(r, c) for r in (u, v, w))
        return pins

    def squares(self):
        # Two perfect matchings in this 4x4 minor, with opposite signs.
        for g in self.inputs:
            for T in combinations(g, 4):
                edges = {}
                for c, col in enumerate(self.C):
                    e = tuple(i for i in T if col[i] == "1")
                    if len(e) == 2:
                        edges.setdefault(e, c)
                if len(edges) < 4:
                    continue
                i, h, k, l = T
                for u in (T, (i, k, h, l), (i, h, l, k)):
                    pairs = [tuple(sorted(e)) for e in zip(u, u[1:] + u[:1])]
                    if all(p in edges for p in pairs):
                        yield ("square", self.flip, *u, *(edges[p] for p in pairs))

    def equation(self, rule, pins=None):
        if rule[0] != "square":
            return super().equation(rule, pins)
        _, flip, i, h, k, l, a, b, c, d = rule
        u, v = (i, h, k, l), (a, b, c, d)
        require(flip == self.flip and len(set(u)) == len(set(v)) == 4, "bad minor")
        e = {}
        for x, y, z in zip(u, u[1:] + u[:1], v):
            for r in u:
                require((self.R[r][z] == "1") == (r in (x, y)), "bad minor entry")
                if pins is not None:
                    pins.add(self.cell(r, z))
            e[self.cell(x, z)], e[self.cell(y, z)] = 1, -1
        return e, 0

    def tests(self):
        # Four distinct planar rays with independent projectors have
        # nonreal cross ratio. c and d evaluate complementary coordinates.
        for x, g in enumerate(self.inputs):
            if len(g) < 5:
                continue
            for z, col in enumerate(self.C):
                plane = [i for i in g if col[i] == "0"]
                for u in combinations(plane, 4):
                    probes = {}
                    for c, col2 in enumerate(self.C):
                        missing = [i for i in u if col2[i] == "0"]
                        if len(missing) == 1:
                            probes.setdefault(missing[0], []).append(c)
                    for i, h in combinations(sorted(probes), 2):
                        k, l = [r for r in u if r not in (i, h)]
                        for c, d in product(probes[i], probes[h]):
                            yield ("real", self.flip, x, i, h, k, l, z, c, d)
        # A sum of nonzero terms with identical phase cannot vanish.
        for i, h in combinations(range(len(self.R)), 2):
            shared = [tuple(c for c in g if self.R[i][c] == self.R[h][c] == "1")
                      for g in self.groups]
            if () in shared:
                for y, terms in enumerate(shared):
                    if len(terms) >= 3:
                        yield ("aligned", self.flip, i, h, shared.index(()), y)

    def target(self, test, pins=None):
        def pin(i, c, bit):
            require(self.R[i][c] == bit, "bad premise")
            if pins is not None:
                pins.add(self.cell(i, c))

        def delta(k, l, c, d):
            return {self.cell(k, c): 1, self.cell(l, d): 1,
                    self.cell(k, d): -1, self.cell(l, c): -1}

        if test[0] == "real":
            _, _, x, i, h, k, l, z, c, d = test
            u = {i, h, k, l}
            require(len(u) == 4 and u <= set(self.inputs[x]), "bad four rays")
            for r in u:
                pin(r, z, "0")
                pin(r, c, "0" if r == i else "1")
                pin(r, d, "0" if r == h else "1")
            return [delta(k, l, c, d)]
        require(test[0] == "aligned", "unknown obstruction")
        _, _, i, h, x, y = test
        require(i < h and x != y, "bad alignment")
        terms = []
        for q in (x, y):
            for c in self.groups[q]:
                if self.R[i][c] == "0":
                    pin(i, c, "0")
                elif self.R[h][c] == "0":
                    pin(h, c, "0")
                else:
                    require(q == y, "missing disjoint input")
                    pin(i, c, "1")
                    pin(h, c, "1")
                    terms.append(c)
        require(len(terms) >= 3, "need at least three terms")
        return [delta(i, h, terms[0], c) for c in terms[1:]]


def discover(mask):
    """Return a JSON proof or None. Passing does not establish feasibility."""
    tables = tables_for(mask)
    for t in tables:
        failure = t.incompatible() or t.axes()
        if failure:
            return {"test": failure, "proofs": []}

    pivots, symbols = {}, {}

    def reduce_row(expr, rhs=0, trace=None):
        vec = {symbols.setdefault(k, len(symbols)): v for k, v in expr.items()}
        trace = {} if trace is None else trace
        while vec:
            k = max(vec)
            if k not in pivots:
                break
            e, b, t = pivots[k]
            m = -vec[k] * e[k]
            add(vec, e, m)
            add(trace, t, m)
            rhs = (rhs + m*b) % 2
        return vec, rhs, trace

    def pack(trace, sign=1):
        return [[sign * coef, list(rule)] for rule, coef in trace.items()]

    for method in (Local.rules, Local.squares):
        for t in tables:
            for rule in method(t):
                expr, b = t.equation(rule)
                vec, rhs, trace = reduce_row(expr, b, {rule: 1})
                if vec:
                    k = max(vec)
                    if abs(vec[k]) == 1:
                        pivots[k] = vec, rhs, trace
                elif rhs:
                    return {"test": ["phase", 0], "proofs": [pack(trace)]}
    for t in tables:
        for test in t.tests():
            proofs = []
            for expr in t.target(test):
                vec, rhs, trace = reduce_row(expr)
                if vec or (rhs and test[0] != "real"):
                    break
                proofs.append(pack(trace, -1))
            else:
                return {"test": list(test), "proofs": proofs}
    return None


def verify(mask, certificate):
    """Replay on fixed reduced profiles, returning sufficient row-major pins."""
    tables = tables_for(mask)

    def orientation(record):
        require(all(type(i) is int and i >= 0 for i in record[1:])
                and record[1] in (0, 1), "bad indices")
        return tables[record[1]]

    test, proofs = certificate["test"], certificate["proofs"]
    t = orientation(test)
    if test[0] == "axis":
        require(not proofs, "redundant proofs")
        return t.check_axis(test)
    if test[0] == "frame":
        _, _, x, *cols = test
        g = t.inputs[x]
        require(not proofs and not any(all(t.probe(g, c) in family for c in cols)
                    for family in families(len(g))), "surviving Naimark class")
        return {t.cell(i, c) for c in cols for i in g}
    pins = set()
    targets = [{}] if test[0] == "phase" else t.target(test, pins)
    require(len(proofs) == len(targets), "missing identity")
    for proof, target in zip(proofs, targets):
        lhs, rhs = {}, 0
        for scale, rule in proof:
            require(type(scale) is int, "noninteger coefficient")
            expr, b = orientation(rule).equation(rule, pins)
            add(lhs, expr, scale)
            rhs += scale * b
        require(lhs == target, "wrong phase identity")
        if test[0] != "real":
            require(rhs % 2 == int(test[0] == "phase"), "wrong parity")
    return pins
