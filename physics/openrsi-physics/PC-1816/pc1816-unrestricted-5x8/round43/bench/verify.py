"""Replay archived quantum-loss certificates and test for their required zeros."""

from fractions import Fraction
from functools import lru_cache
import gzip
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations, product
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
R16 = HERE.parents[1] / "round16"
R17 = HERE.parents[1] / "round17"
FIRST = 115206298083
TWISTS = {
    "f9_unit": ("normalized_zeros.json", "F9-unit-twist"),
    "f9_null": ("zeros.json", "F9-twist"),
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


@lru_cache(None)
def module(path):
    spec = spec_from_file_location(path.stem, path)
    obj = module_from_spec(spec)
    spec.loader.exec_module(obj)
    return obj


@lru_cache(None)
def templates():
    with gzip.open(R17 / "cores/classes.json.gz", "rt") as src:
        data = json.load(src)
    mandatory = frozenset(map(tuple, data["mandatory"]))
    optional = tuple(map(tuple, data["optional"]))
    keys = tuple(k for k, count in data["classes"])
    require(len(mandatory) == 26 and len(mandatory.union(optional)) == 66
            and len(optional) == 40 and len(keys) == len(set(keys)) == 5939
            and keys[0] == FIRST, "wrong template archive")
    twists = {
        name: frozenset(map(tuple, json.loads((R16 / "finite9/twist" / path).read_text())))
        for name, (path, _) in TWISTS.items()
    }
    return mandatory, optional, keys, twists


def core_zeros(key):
    mandatory, optional, keys, _ = templates()
    require(key in keys, "unknown Round 17 core")
    return mandatory.union(z for k, z in enumerate(optional) if key >> k & 1)


def conditional_record(key):
    """Read just one dual from the compact single-line JSON archive."""
    tag = '"%s":' % key
    with gzip.open(R17 / "conditional/certificates.json.gz", "rt") as src:
        buf = ""
        while True:
            chunk = src.read(65536)
            require(chunk, "missing dual for core %s" % key)
            buf += chunk
            start = buf.find(tag)
            if start >= 0:
                return json.JSONDecoder().raw_decode(buf[start + len(tag):] + src.read(65536))[0]
            buf = buf[-len(tag):]


@lru_cache(None)
def conditional_bound(key):
    # The checker builds all conditional blocks directly from our zero set.
    return module(R17 / "conditional/verify.py").check(core_zeros(key), conditional_record(key))


@lru_cache(None)
def twist_bound(name):
    """Independently assemble the Round 16 first-moment integer dual."""
    zeros = templates()[3][name]
    with gzip.open(R16 / "bell/duals.json.gz", "rt") as src:
        record = json.load(src)[TWISTS[name][1]]
    eq, shift = record["equalities"], record["shift"]
    require(len(eq) == 34 and all(type(n) is int for n in eq)
            and type(shift) is int and shift >= 0, "bad dual scales")
    den = 10**9
    # In a real Gram matrix, vector 0 is the common unit vector. Each setting
    # retains two answer vectors. Its third equals the unit minus these two.
    unit = {0: 1}
    slots = []
    for i in range(11):
        j = 2 * i + 1
        slots += [{j: 1}, {j + 1: 1}, {0: 1, j: -1, j + 1: -1}]
    dual = [[2 * shift * (i == j) for j in range(23)] for i in range(23)]

    def add(x, y, w):
        for i, a in x.items():
            for j, b in y.items():
                dual[i][j] += a * b * w
                dual[j][i] += a * b * w

    add(unit, unit, eq[0])
    for i in range(11):
        for k, (a, b) in enumerate(combinations(range(3), 2)):
            add(slots[3 * i + a], slots[3 * i + b], eq[1 + 3 * i + k])
    for i, a, j, b in zeros:
        add(slots[3 * i + a], slots[15 + 3 * j + b], den)
    for k, multiplier in record["inequalities"]:
        require(type(k) is int and 0 <= k < 270 and type(multiplier) is int
                and multiplier >= 0, "bad nonnegativity multiplier")
        add(slots[k // 18], slots[15 + k % 18], -multiplier)
    # Check positive definiteness exactly with fraction-free elimination.
    require(module(R17 / "conditional/verify.py").positive(dual), "nonpositive Bell dual")
    floor = Fraction(-eq[0] - 12 * shift, den)
    require(floor > 0, "no loss bound")
    return floor


def groups(profile, n, mapping):
    """Pull each ternary target outcome back to its coarse-graining fibre."""
    if mapping is None:
        if list(profile[:n]) != [3] * n:
            return None
        mapping = [(i, (0, 1, 2)) for i in range(n)]
    require(len(mapping) == n and len({i for i, labels in mapping}) == n,
            "expected distinct source inputs")
    result = []
    for i, labels in mapping:
        require(type(i) is int and 0 <= i < len(profile) and len(labels) == profile[i]
                and all(type(v) is int and 0 <= v < 3 for v in labels), "invalid outcome map")
        offset = sum(profile[:i])
        result.append([[offset + j for j, a in enumerate(labels) if a == k] for k in range(3)])
    return result


def veto(mask, alice=None, bob=None):
    """Return (certificate name, loss floor) for a matched subpredicate, else None.

    A map lists (source input, tuple of target labels) per ternary target input.
    Without maps only the leading 5 and 6 inputs in their given order are used.
    The mask must use the Round 43 format. Only literal zeros count as forbidden.
    """
    aa = groups(mask["alice"], 5, alice)
    bb = groups(mask["bob"], 6, bob)
    if aa is None or bb is None:
        return None
    rows = mask["rows"]
    zeros = {(i, a, j, b)
             for i, A in enumerate(aa) for a, u in enumerate(A)
             for j, B in enumerate(bb) for b, v in enumerate(B)
             if all(rows[r][c] == "0" for r in u for c in v)}
    mandatory, optional, keys, twists = templates()
    for name, forbidden in twists.items():
        if forbidden <= zeros:
            return name, twist_bound(name)
    if mandatory <= zeros:
        bits = sum(1 << i for i, z in enumerate(optional) if z in zeros)
        for key in keys:
            if bits & key == key:
                return ("core" if key == FIRST else "core-%d" % key), conditional_bound(key)
    return None


def encode(zeros):
    require(all(0 <= i < 5 and 0 <= j < 6 and 0 <= a < 3 and 0 <= b < 3
                for i, a, j, b in zeros), "out-of-range entry")
    return {"alice": [3] * 5, "bob": [3] * 6,
            "rows": ["".join("0" if (i, a, j, b) in zeros else "1"
                             for j in range(6) for b in range(3))
                     for i in range(5) for a in range(3)]}


def has_strategy(zeros):
    for word in product(range(3), repeat=5):
        if all(any(all((i, a, j, b) not in zeros for i, a in enumerate(word))
                   for b in range(3)) for j in range(6)):
            return True
    return False


def verify():
    plane = module(R16 / "control25/verify.py").Geometry()
    full = {(i, a, j, b)
            for i, k in enumerate([0, 30, 154, 384, 515])
            for j, l in enumerate([5, 2, 59, 266, 188, 155])
            for a, r in enumerate(plane.bases[k]) for b, s in enumerate(plane.bases[l])
            if plane.dot(plane.rays[r], plane.rays[s]) == 0}
    mandatory, optional, keys, twists = templates()
    require(full == mandatory.union(optional), "wrong F25 geometry")
    ff = module(R16 / "finite9/geometry.py")
    _, A = ff.geometries()
    for name, c, ai, bj in [
        ("f9_unit", 4, (0, 1, 6, 26, 33), (2, 13, 14, 15, 27, 36)),
        ("f9_null", 1, (0, 1, 2, 45, 55), (0, 6, 11, 15, 27, 28)),
    ]:
        _, B = ff.geometries(((0, 1, 1), (1, 0, c), (1, ff.BAR[c], 0)))
        expected = {(i, a, j, b) for i, k in enumerate(ai) for j, l in enumerate(bj)
                    for a, r in enumerate(A[k]) for b, s in enumerate(B[l]) if not ff.inner(r, s)}
        require(twists[name] == expected, "wrong F9 geometry")
    core = core_zeros(FIRST)
    require(len(core) == 46 and all(has_strategy(core - {z}) for z in core),
            "not a minimal core")
    for name, zeros in {"f25": full, "core": core, **twists}.items():
        mask = encode(zeros)
        require(json.loads((HERE / (name + ".json")).read_text()) == mask, "wrong " + name)
        require(not has_strategy(zeros), "classical solution")
        result = veto(mask)
        require(result and result[1] > 0, "missing bound")
        partial = dict(mask, rows=[r.replace("1", "?") for r in mask["rows"]])
        require(veto(partial) == result, "incorrect partial-mask handling")
        print(f"{name}: {len(zeros)} zeros, no classical strategy, loss sum >= {result[1]}")
    require(veto(encode(core - {min(core)})) is None, "vetoed a classical game")
    require(veto(encode(core_zeros(keys[-1])))[0] == "core-%s" % keys[-1],
            "failed secondary archive lookup")
    # Duplicate the first answer on both sides. A missing entry anywhere in
    # the fibre must break the veto for a critical coarse zero.
    rows = encode(core)["rows"]
    refined = {"alice": [4] + [3] * 4, "bob": [4] + [3] * 5,
               "rows": [r[0] + r for r in [rows[0]] + rows]}
    mapping = [(0, (0, 0, 1, 2))] + [(i, (0, 1, 2)) for i in range(1, 6)]
    require(veto(refined, mapping[:5], mapping) == veto(encode(core)), "refinement failure")
    i, a, j, b = next(z for z in core if z[:2] == (0, 0) or z[2:] == (0, 0))
    row = 3 * i + a + 1
    col = 3 * j + b + 1
    r = refined["rows"][row]
    refined["rows"][row] = r[:col] + "?" + r[col + 1:]
    require(veto(refined, mapping[:5], mapping) is None, "accepted incomplete fibre")


if __name__ == "__main__":
    verify()
