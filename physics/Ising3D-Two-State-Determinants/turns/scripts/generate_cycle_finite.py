"""Generate the cyclic characteristic-three rows and their cofactor witnesses.

The C++ search supplies candidate polynomials. Recheck each claimed equality
by direct multiplication using FLINT, without trusting the search. With
--json FILE also save the cofactor vectors indexed by certificate name.
"""
from argparse import ArgumentParser
from json import dumps, loads
from os import environ
from pathlib import Path
from subprocess import run
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / "research" / "directional_turns"))
from cyclic import R, a, b, c, d, x, y, ZERO, WEIGHTS, rows, reduced, write

# The lower weighted cutoffs suffice without the original rows 16, 20 and 22.
ORDER = [4, 12, 18, 8, 24, 10, 14]


def unpack(key):
    return tuple((key >> (6 * i)) & 63 for i in range(6))


def generators(red, q, labels):
    """Eliminate the sixth row, using d as the homogenizing variable."""
    target = {4: 1, 6: 11, 8: 125, 10: 1650, 12: 24044, 14: 372365,
              18: 100505204, 24: 533917594764}
    assert all(not m[-1] for m in (d-red[6]).to_dict())
    sub = d-red[6]+q*target[6]*d
    for n in labels:
        degree = n//3 if n % 6 == 0 else n
        rhs = q*target[n]
        if n == 18:
            rhs, rem = divmod(rhs-(q*target[6])**3, 3)
            assert not rem
        yield degree, (red[n].compose(a, b, x, y, c, sub)-rhs*d**(degree//2)) % 3


def data(red):
    """name, generator indices, generators, target base, weight, power"""
    for br, omit in ((1, 4), (2, 18)):
        idx = [k for k in ORDER if k != omit]
        gens = list(generators(red, 0, idx))
        for name, v in zip("xy", (x, y)):
            yield f"no{br}.{name}", idx + [1], gens + [(1, c)], v, 1, 15
        for name, v in zip("abxy", (a-c, b+c, x-c, y+c)):
            yield f"yes{br}.{name}", idx, gens, c*v, 2, 11
    for q in (1, 2, 4, 5, 7, 8):
        yield f"unit{q}", ORDER, list(generators(red, q, ORDER)), d, 2, 12


def search(exe, name, gens, v, wt, power):
    src, base, coeff = [exe.with_suffix(e) for e in (".in", ".base", ".out")]
    write(gens, [], src)
    # Cases with zero target and c nonzero use only the five linear variables.
    # Removing the unused homogenizer avoids unrelated columns.
    nv = 5 if name.startswith("yes") else 6
    if nv == 5:
        assert all(all(m[-1] == 0 for m in g.monoms()) for _, g in gens)
        src.write_text("5 1 1 1 1 1\n" + src.read_text().split("\n", 1)[1])
    write([(wt, v)], [], base)
    base.write_text(base.read_text().split("\n", 1)[1])
    run([exe, src, base, str(power), str(power), coeff, "2"],
        check=True, capture_output=True)
    records = iter(coeff.read_text().splitlines())
    assert tuple(map(int, next(records).split())) == (nv, *WEIGHTS[:nv])
    assert tuple(map(int, next(records).split())) == (power, wt * power)
    cert = []
    for i, (deg, _) in enumerate(gens):
        j, w, n = map(int, next(records).split())
        assert i == j and w + deg == wt * power
        entries = dict(tuple(map(int, next(records).split())) for _ in range(n))
        assert len(entries) == n
        cert.append(entries)
    assert next(records, None) is None
    return cert


def verify(gens, cert, v, wt, power):
    value = ZERO
    assert len(gens) == len(cert)
    for (deg, g), entries in zip(gens, cert):
        terms = {}
        for key, t in entries.items():
            assert 0 <= key < (1 << 36) and t in (1, 2)
            e = unpack(key)
            assert sum(i*j for i, j in zip(e, WEIGHTS)) == wt*power - deg
            terms[e] = t
        value += g * R.from_dict(terms)
    assert not ((value - v**power) % 3)


def certificates(red, use_json=None):
    cached = loads(use_json.read_text()) if use_json else None
    out = {}
    with TemporaryDirectory() as temp:
        exe = Path(temp) / "cycle"
        if not cached:
            run([environ.get("CXX", "c++"), "-std=c++17", "-O3",
                 HERE / "cycle_cofactors.cpp", "-o", exe], check=True)
        for name, _, gens, v, wt, power in data(red):
            if cached:
                cf = [{int(k): t for k, t in p.items()} for p in cached[name]]
            else:
                cf = search(exe, name, gens, v, wt, power)
            verify(gens, cf, v, wt, power)
            out[name] = cf
            print(f"{name} verified {sum(map(len,cf))} cofactor terms", flush=True)
    return out


def encode(terms):
    ordered = []
    for m, t in terms:
        assert len(m) == 6 and all(0 <= i < 25 for i in m)
        key = sum(int(e) * 25**i for i, e in enumerate(m[1:]))
        digit = 2*key + int(t)
        assert t in (1, 2) and 0 < digit < 2**24
        ordered.append(digit)
    ordered.sort()
    assert len({(j-1)//2 for j in ordered}) == len(ordered)
    leaves = []
    for i in range(0, len(ordered), 32):
        chunk = ordered[i:i+32]
        word = sum(digit << (24*j) for j, digit in enumerate(chunk))
        leaves.append(f"(.batch {len(chunk)-1} {word})")

    def tree(nodes):
        if len(nodes) == 1:
            return nodes[0]
        mid = len(nodes)//2
        split = "\n      " if len(nodes) >= 3 else " "
        return f"(.sum {tree(nodes[:mid])}{split}{tree(nodes[mid:])})"

    assert leaves
    return tree(leaves)


def render(red, cert):
    result = [
        "import Turns.CycleFiniteEncoding",
        "",
        "/-! Cyclic rooted rows and candidate cofactor vectors.",
        "Generated by turns/scripts/generate_cycle_finite.py. -/",
        "",
        "namespace Turns.CycleFinite",
        "",
        "set_option maxHeartbeats 0", "set_option maxRecDepth 32768",
        "",
        "def input : ℕ → List (ℕ × Data)",
    ]
    for n in sorted([*ORDER, 6]):
        groups = {}
        for mon, value in red[n].to_dict().items():
            groups.setdefault(mon[-1], []).append(((*mon[:-1], 0), int(value)))
        parts = [f"({i}, {encode(groups[i])})" for i in sorted(groups)]
        result.append(f"  | {n} => [" + ",\n    ".join(parts) + "]")
    result.append("  | _ => []")
    for key, labels, _, _, _, _ in data(red):
        name = key.title().replace(".", "")
        result += ["", f"def cofs{name} : List (ℕ × Data) := ["]
        assert len(labels) == len(cert[key])
        parts = []
        for idx, entries in zip(labels, cert[key]):
            if entries:
                tree = encode((unpack(k), t) for k, t in entries.items())
                parts.append(f"  ({idx}, {tree})")
        result.append(",\n".join(parts) + "]")
    result += ["", "end Turns.CycleFinite", ""]
    return "\n".join(result)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare the generated Lean file")
    parser.add_argument("--json", type=Path, help="write the vectors as JSON")
    parser.add_argument("--from-json", type=Path, help="recheck cached vectors instead of searching")
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Run without -O so every verification is enabled")
    red = reduced(rows(24))
    cert = certificates(red, args.from_json)
    if args.json:
        args.json.write_text(dumps(cert, separators=(",", ":")))
    output = HERE.parent / "Turns" / "CycleFiniteData.lean"
    text = render(red, cert)
    if args.check:
        assert output.read_text() == text, output
        print("Verified", output.name)
    else:
        output.write_text(text)
        print("Wrote", output.name)


if __name__ == "__main__":
    main()
