"""Generate the Frobenius-chain cofactors for the nonzero reversal chart.

    python3 turns/scripts/generate_reversal_radical.py --output radical.cof

Read the nine packed Lean rows in the variables a,b,e,g,h. Homogenize with
a sixth variable of weight one and use the elimination code in cycle_cofactors.cpp
at weight 30. Each target has a three-step certificate over F_3

    u^3 = v + sum_i c_i G_i,

where the next u is the current v and the final v is zero. The .cof file
uses one-based target and step numbers, then the remainder's length and terms.
The nine cofactor blocks each start with a zero-based row, degree and length.
An empty cofactor may use degree zero. Exponents use six bits per variable,
least significant first. A separate direct product check precedes publication.
"""
import argparse
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory
from textwrap import indent

HERE = Path(__file__).resolve().parent
ROWS = HERE.parent / "Turns"
orders = (12, 8, 24, 10, 30, 14, 16, 20, 22)


def read_row(n):
    """Decode 42-bit entries from the Lean archive, preserving input order."""
    suffix = f"Row{n}" if n in (14, 16, 20, 22) else "Rows"
    source = (ROWS / f"ReversalPolesRad{suffix}.lean").read_text()
    _, start, tail = source.partition(f"def G{n} : Chain := packed [")
    body, end, _ = tail.partition("]")
    if not start or not end:
        raise ValueError(f"missing packed row G{n}")
    terms = {}
    for block in re.split(r"(?<=\))\s*,\s*(?=\()", body.strip()):
        match = re.fullmatch(r"\((\d+),\s*(0x[0-9a-fA-F]+)\)", block)
        if not match:
            raise ValueError(f"invalid packed block in G{n}")
        count, bits = int(match[1]), int(match[2], 16)
        for _ in range(count):
            word, bits = bits & ((1 << 42) - 1), bits >> 42
            m = tuple((word >> (6 * j)) & 63 for j in range(5))
            c = word >> 30
            if m in terms or c not in (1, 2):
                raise ValueError(f"invalid term in G{n}: {m}, {c}")
            terms[m] = c
        if bits or not count:
            raise ValueError(f"invalid block size in G{n}")
    return terms


def targets():
    """The six chart polynomials from ReversalPolesRadSix.lean."""
    for formula in (
        "g bh b -e",
        "bb bh -eh e",
        "ab bh b",
        "bhh -aa ah -bh eh b e",
        "ahh -hhh -aa ah -bh eh -a -b e h",
        "eb -ea -eh",
    ):
        yield {tuple(t.count(x) for x in "abegh"): 1 + int(t.startswith("-"))
               for t in formula.split()}


def weight(m):
    return sum(m) + m[3]


def write_poly(f, terms):
    degree = max(map(weight, terms))
    if degree > 30:
        raise ValueError(f"row degree {degree} exceeds the search bound")
    print(degree, len(terms), file=f)
    for m, c in terms.items():
        homogeneous = (*m, degree - weight(m))
        print(sum(e << (6 * j) for j, e in enumerate(homogeneous)), c, file=f)


def inputs(rows, bases):
    with rows.open("w") as f:
        print("6 1 1 1 2 1 1", file=f)
        for n in orders:
            write_poly(f, read_row(n))
    with bases.open("w") as f:
        for p in targets():
            write_poly(f, p)


def replace_once(source, old, new):
    if source.count(old) != 1:
        raise ValueError(f"cycle_cofactors.cpp has changed near {old!r}")
    return source.replace(old, new)


def solver_source():
    """Reuse the degree tables and reverse propagation for all eighteen steps."""
    source = (HERE / "cycle_cofactors.cpp").read_text()
    # The search normally tests one power in each degree. For a Frobenius
    # chain, finish all the tables first and reuse them without freeing T.
    setup = source[:source.index("    fclose(f); f = fopen(argv[2]")]
    init = source[source.index("    G[0].K"):source.index("    Poly power =")]
    forward = source[source.index("        CHECK(d < 64)"):source.index("        if (d % bd")]
    reverse = source[source.index("    // reverse mode:"):source.index("    FILE *o = fopen(argv[5]")]
    reverse = replace_once(reverse, "        g.T = Mat();", "")
    return setup + """
    fclose(f);
    CHECK(kmin == 1 && kmax == 30 && NV == 6 && gen.size() == 9);
    f = fopen(argv[2], "r"); CHECK(f);
    vector<Poly> tests;
    while (readpoly(f, deg, p)) { enc(p); tests.push_back(p); }
    fclose(f); CHECK(tests.size() == 6);
""" + init + """
    const int D = kmax;
    for (int d = 1; d <= D; ++d) {
""" + forward + r"""
    }
    FILE *o = fopen(argv[5], "w"); CHECK(o);
    auto affine = [&](u64 m) { return m - X(perm[5]) * ex(m, perm[5]); };
    for (int i = 1; i <= 6; ++i) {
        Poly v = tests[i - 1];
        for (int j = 1; j <= 3; ++j) {
            Poly t;
            for (auto [m, c] : v) {
                m = affine(m);
                CHECK(3 * wdeg(m) <= D);
                t.push_back({3*m + (D - 3*wdeg(m)) * X(perm[5]), c});
            }
            vector<Record> trec;
            v.clear();
            // For four targets, the first two cubes already fit the search
            // degree without an intervening reduction. Retain the first cube.
            if (j == 1 && i != 4 && i != 5) {
                v = t;
            } else {
                vector<Tr> out;
                reduce_rec(t, D, 0, false, out, &trec);
                eachtrit(out.data(), out.size(), [&](size_t b, int c) {
                    v.push_back({G[D].B[b], c});
                });
            }
            CHECK(j < 3 || v.empty());
            fprintf(o, "%d %d %zu\n", i, j, v.size());
            for (auto [m, c] : v)
                fprintf(o, "%llu %d\n", (unsigned long long)dec(affine(m)), c);
            if (trec.empty()) {
                for (size_t a = 0; a < gen.size(); ++a) fprintf(o, "%zu 0 0\n", a);
                continue;
            }
""" + indent(reverse, "        ") + r"""
            for (size_t a = 0; a < gen.size(); ++a) {
                size_t count = 0;
                for (auto z : cof[a]) count += z != 0;
                fprintf(o, "%zu %d %zu\n", a, D - gd[a], count);
                for (size_t m = 0; m < cof[a].size(); ++m) if (cof[a][m]) {
                    auto key = dec(affine(monos[D - gd[a]][m]));
                    fprintf(o, "%llu %d\n", (unsigned long long)key, cof[a][m]);
                }
            }
        }
    }
    CHECK(fclose(o) == 0);
}
"""

# Independent of the elimination code. Coordinates add without carries
# in radices (31,31,31,16,31) for every product of weight at most 30.
CHECKER = r"""
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <stdexcept>
#include <utility>
#include <vector>

using Poly = std::vector<std::pair<int,int>>;

static void check(bool ok) {
    if (!ok) throw std::runtime_error("invalid certificate or input");
}

static int number(std::istream &f) {
    int x;
    check(bool(f >> x));
    return x;
}

static Poly terms(std::istream &f, int degree, bool homogeneous) {
    const int n = number(f);
    // There are 174624 affine monomials of weight <= 30. For a given
    // product coefficient, each distinct row term matches at most one
    // cofactor term, so nine products fit comfortably into signed int.
    check(0 <= n && n <= 174624 && 0 <= degree && degree <= 30);
    Poly p;
    std::set<int> seen;
    for (int t = 0; t < n; ++t) {
        std::uint64_t key;
        check(bool(f >> key));
        int c = number(f);
        check(c == 1 || c == 2);
        int index = 0, stride = 1, w = 0;
        for (int i = 0; i < 5; ++i) {
            int e = key & 63;
            key >>= 6;
            w += (i == 3 ? 2 : 1) * e;
            index += stride * e;
            stride *= (i == 3 ? 16 : 31);
        }
        check(w <= degree && key == (homogeneous ? degree - w : 0));
        check(seen.insert(index).second);
        p.push_back({index, c});
    }
    return p;
}

int main(int argc, char **argv) {
    check(argc == 4);
    std::ifstream rows(argv[1]), bases(argv[2]), data(argv[3]);
    for (int x : {6,1,1,1,2,1,1}) check(number(rows) == x);
    std::vector<Poly> g;
    int weights[] = {4,8,8,10,10,14,16,20,22};
    for (int d : weights) {
        check(number(rows) == d);
        g.push_back(terms(rows, d, true));
    }
    std::vector<int> diff(31 * 31 * 31 * 16 * 31);
    for (int i = 1; i <= 6; ++i) {
        int d = number(bases);
        check(0 < d && d <= 10);
        Poly u = terms(bases, d, true);
        check(!u.empty());
        for (int j = 1; j <= 3; ++j) {
            check(number(data) == i && number(data) == j);
            Poly v = terms(data, 10, false);
            check(j < 3 || v.empty());
            std::fill(diff.begin(), diff.end(), 0);
            for (auto [m,c] : u) diff[3*m] += c;
            for (auto [m,c] : v) diff[m] -= c;
            for (int k = 0; k < 9; ++k) {
                check(number(data) == k);
                int deg = number(data);
                Poly h = terms(data, deg, false);
                check(deg == 30 - weights[k] || (!deg && h.empty()));
                for (auto [m,c] : h)
                    for (auto [n,b] : g[k]) diff[m+n] -= c*b;
            }
            for (int value : diff) if (value % 3) {
                std::cerr << "product mismatch at target " << i << ", step " << j << '\n';
                return 1;
            }
            u = std::move(v);
        }
    }
    for (auto f : {&rows, &bases, &data}) {
        *f >> std::ws;
        check(f->eof());
    }
    std::cout << "All 18 identities verified by direct multiplication over F_3.\n";
}
"""


def compile_program(directory, name, source):
    cpp, exe = directory / (name + ".cpp"), directory / name
    cpp.write_text(source)
    subprocess.run(["clang++", "-std=c++17", "-march=native", "-O3",
                    cpp, "-o", exe], check=True)
    return exe


def generate(output):
    """Generate and verify the text certificate before replacing output."""
    output = Path(output)
    output.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(prefix="radical-", dir=output.parent.resolve()) as tmp:
        work = Path(tmp)
        rows, bases = work / "rows.in", work / "bases.in"
        inputs(rows, bases)
        solver = compile_program(work, "solver", solver_source())
        checker = compile_program(work, "checker", CHECKER)
        result = work / "radical.cof"
        subprocess.run([solver, rows, bases, "1", "30", result, "4"],
                       check=True, stdout=subprocess.DEVNULL)
        subprocess.run([checker, rows, bases, result], check=True)
        result.replace(output)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True,
                        help="destination of the checked cofactor archive")
    generate(parser.parse_args().output)
