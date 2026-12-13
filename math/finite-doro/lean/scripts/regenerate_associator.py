"""Regenerate the finite Doro associator certificate using LADR 2009-11A.

From the Lake project, run `python3 scripts/regenerate_associator.py --check` with
`prover9` and `prooftrans` on PATH. This script only translates proofs. Lean checks
the generated terms against the Moufang identities and the explicitly listed inputs.
"""

import argparse
import re
import subprocess
import tempfile
import textwrap
from pathlib import Path

arguments = argparse.ArgumentParser(description=__doc__)
arguments.add_argument("--prover9", default="prover9")
arguments.add_argument("--prooftrans", default="prooftrans")
arguments.add_argument(
    "--output",
    type=Path,
    default=Path(__file__).resolve().parents[1]
    / "DoroPilot"
    / "AssociatorCertificate.lean",
)
arguments.add_argument(
    "--check", action="store_true", help="verify identical regenerated source"
)
args = arguments.parse_args()
scratch = tempfile.TemporaryDirectory(prefix="doro-associator-")
workdir = Path(scratch.name)
search_input = """set(auto).
assign(max_seconds,{seconds}).
assign(max_megs,500).
assign(max_weight,25).
op(500,infix, *).
formulas(sos).
1*x=x.
x*1=x.
i(x)*(x*y)=y.
x*(i(x)*y)=y.
(y*x)*i(x)=y.
(y*i(x))*x=y.
i(x*y)=i(y)*i(x).
i(i(x))=x.
(x*y)*(u*x)=(x*(y*u))*x.
((x*y)*x)*u=x*(y*(x*u)).
((u*x)*y)*x=u*(x*(y*x)).
(x*y)*x=x*(y*x).
(x*x)*y=x*(x*y).
(y*x)*x=y*(x*x).
c*x=x*c.
(c*c)*(x*y)=(c*x)*(c*y).
(x*x)*(c*y)=(x*c)*(x*y).
(c*(a*b))*d=(c*a)*b.
end_of_list.
formulas(goals).
{goal}.
end_of_list.
"""

for stem, seconds, goal in [("one", 30, "d*a=a*d"), ("ab", 90, "(d*a)*b=d*(a*b)")]:
    problem = workdir / f"{stem}.in"
    problem.write_text(search_input.format(seconds=seconds, goal=goal))
    with (workdir / f"{stem}.out").open("w+") as prover_output:
        subprocess.run(
            [args.prover9, "-f", str(problem)], stdout=prover_output, check=True
        )
        prover_output.seek(0)
        with (workdir / f"{stem}.ivy").open("w") as expanded:
            subprocess.run(
                [args.prooftrans, "ivy"],
                stdin=prover_output,
                stdout=expanded,
                check=True,
            )


def expr(s):
    a = iter(re.findall(r"\(|\)|[^\s()]+", s))

    def parse(x):
        if x != "(":
            return x
        r = []
        for y in a:
            if y == ")":
                break
            r.append(parse(y))
        return tuple(r)

    return parse(next(a))


def variables(t):
    if isinstance(t, str):
        return {t} if t.startswith("v") else set()
    return set().union(*(variables(x) for x in t[1:]))


def subst(t, m):
    if isinstance(t, str):
        return m.get(t, t)
    return tuple(subst(x, m) for x in t)


def lean(t):
    if isinstance(t, str):
        return t
    k, *v = t
    if k == "*":
        return "(" + lean(v[0]) + " * " + lean(v[1]) + ")"
    if k == "i":
        return "(loopInv " + lean(v[0]) + ")"
    if k == "one_for_ivy":
        return "(1 : L)"
    if k in ("a", "b", "c", "d"):
        return "q." + k
    raise ValueError(t)


def replace(t, at, r):
    if not at:
        return r
    i, *rest = at
    return t[:i] + (replace(t[i], rest, r),) + t[i + 1 :]


def fixvar(v):
    return int(v[1:])


prefix = """import DoroPilot.CanonicalTriality

/-!
# Equational certificates for the associator of a commuting generator

The following equational proof was found with Prover9 and expanded by prooftrans.
Regenerate it with `python3 scripts/regenerate_associator.py` (LADR 2009-11A).
Each step is an ordinary Lean equality, obtained by substitution, symmetry, transitivity,
or congruence. The six endpoints used by the mathematical argument are collected at the end.
-/

namespace Doro.AssociatorCertificate

set_option linter.unusedSectionVars false

variable {L : Type*} [MoufangLoop L]

structure Inputs (L : Type*) [MoufangLoop L] where
  c : L
  a : L
  b : L
  d : L
  comm : ∀ x, c * x = x * c
  medialLeft : ∀ x y, (c * c) * (x * y) = (c * x) * (c * y)
  medialMixed : ∀ x y, (x * x) * (c * y) = (x * c) * (x * y)
  assoc : (c * (a * b)) * d = (c * a) * b

variable (q : Inputs L)
include q

"""
# Canonicalize open equations up to their (possibly renamed) universally bound variables.
known_equations = {}
definitions = []
roots = []
specials = [
    ("commuteA", "(= (* (d) (a)) (* (a) (d)))"),
    ("commuteB", "(= (* (d) (b)) (* (b) (d)))"),
    ("associateCA", "(= (* (* (c) (a)) (d)) (* (c) (* (a) (d))))"),
    ("interchangeCB", "(= (* (d) (* (c) (b))) (* (c) (* (d) (b))))"),
    ("associateAB", "(= (* (* (d) (a)) (b)) (* (d) (* (a) (b))))"),
    ("cube", "(= (* (d) (* (d) (d))) (one_for_ivy))"),
]
wanted = {expr(s): name for name, s in specials}
# Each object stores its root form and a Lean expression which proves it for a given substitution.
axiom_names = {
    0: "Eq.refl v0",
    2: "Loop.one_mul v0",
    3: "Loop.mul_one v0",
    4: "loopInv_mul_cancel_left v0 v1",
    5: "mul_loopInv_cancel_left v0 v1",
    6: "mul_loopInv_cancel_right v0 v1",
    7: "loopInv_mul_cancel_right v0 v1",
    8: "loopInv_mul_rev v0 v1",
    9: "loopInv_loopInv v0",
    10: "MoufangLoop.moufang v0 v1 v2",
    12: "MoufangLoop.moufang_left v0 v1 v2",
    13: "MoufangLoop.moufang_right v1 v2 v0",
    14: "MoufangLoop.flexible v0 v1",
    15: "leftAlt v0 v1",
    16: "rightAlt v0 v1",
    17: "q.comm v0",
    18: "q.medialLeft v0 v1",
    20: "q.medialMixed v0 v1",
    22: "q.assoc",
}
prefix += """private theorem leftAlt (x y : L) : (x * x) * y = x * (x * y) := by
  simpa only [Loop.one_mul, Loop.mul_one] using MoufangLoop.moufang_left x 1 y

private theorem rightAlt (x y : L) : (x * y) * y = x * (y * y) := by
  simpa only [Loop.one_mul, Loop.mul_one] using MoufangLoop.moufang_right y 1 x

"""
# leftAlt/rightAlt inherit include q; pass it explicitly.
axiom_names[15] = "leftAlt q v0 v1"
axiom_names[16] = "rightAlt q v0 v1"
count = 0
for fname in ["one.ivy", "ab.ivy"]:
    row = {}

    # Inline flips and substitutions. Shared paramodulation nodes have named Lean proofs.
    def call(j, m):
        form, kind, info = row[j]
        if kind == "input":
            return re.sub(r"\bv\d+\b", lambda r: lean(subst(r[0], m)), info)
        if kind == "flip":
            return "(" + call(info, m) + ").symm"
        if kind == "instantiate":
            root, sub = info
            return call(
                root, {v: subst(sub.get(v, v), m) for v in variables(row[root][0])}
            )
        name, vv = info
        return " ".join([name, "q"] + [lean(subst(v, m)) for v in vv])

    neg = {}
    for line in (workdir / fname).read_text().splitlines():
        if not re.match(r"^\(\w+ \(", line):
            continue
        j, op, f, _ = expr(line)
        if not isinstance(f, str) and f[0] == "not":
            neg[j] = (op, f[1])
        if isinstance(f, str) or f[0] != "=":
            continue
        vv = sorted(variables(f), key=fixvar)
        key = subst(f, {v: "v" + str(i) for i, v in enumerate(vv)})
        if key in known_equations:
            old = known_equations[key]
            row[j] = (f, "reference", (old, vv))
            if f in wanted:
                roots.append((wanted[f], old))
            continue
        if op[0] == "input":
            assert int(j) in axiom_names, (j, f)
            row[j] = (f, "input", axiom_names[int(j)])
            continue
        if op[0] == "flip":
            row[j] = (f, "flip", op[1])
            continue
        if op[0] == "instantiate":
            row[j] = (f, "instantiate", (op[1], {v: w for v, _, w in op[2]}))
            continue
        assert op[0] == "paramod", op
        # Rewrite exactly one subterm of one side of the target equality. The kernel
        # checks both the rewritten context and the two endpoints of the resulting step.
        _, fr, frpath, into, topath = op
        ei = row[fr][0]
        ej = row[into][0]
        path = list(map(int, topath))
        axis, *inner = path
        direction = int(frpath[0])
        assert len(frpath) == 1 and replace(ej, path, ei[3 - direction]) == f, (
            j,
            f,
            op,
        )
        if direction == 1:
            pf = "(" + call(fr, {}) + ")"
        else:
            pf = "(" + call(fr, {}) + ").symm"
        if inner:
            pf = (
                "(congrArg (fun slot : L => "
                + lean(replace(ej[axis], inner, "slot"))
                + ") "
                + pf
                + ")"
            )
        dest = "(" + call(into, {}) + ")"
        proof = pf + ".symm.trans " + dest if axis == 1 else dest + ".trans " + pf
        # Variables occurring only in a proof may be specialized arbitrarily.
        extras = sorted((variables(ei) | variables(ej)) - set(vv), key=fixvar)
        for v in extras:
            if v not in vv:
                proof = re.sub(r"\b" + v + r"\b", "(1 : L)", proof)
        count += 1
        name = "s" + str(count)
        known_equations[key] = name
        row[j] = (f, "reference", (name, vv))
        if f in wanted:
            roots.append((wanted[f], name))
        define = (
            "private theorem "
            + name
            + (" (" + " ".join(vv) + " : L)" if vv else "")
            + " :\n    "
            + lean(f[1])
            + " = "
            + lean(f[2])
            + " :=\n  "
            + proof
            + "\n"
        )
        definitions.append((name, define))
    for j, (f, _, _) in row.items():
        if f not in wanted or wanted[f] in dict(roots):
            continue
        n = "s" + str(count + 1)
        count += 1
        roots.append((wanted[f], n))
        definitions.append(
            (
                n,
                "private theorem "
                + n
                + " : "
                + lean(f[1])
                + " = "
                + lean(f[2])
                + " := "
                + call(j, {})
                + "\n",
            )
        )
    # The second search rewrites its ground denial to t ≠ t. Read that path
    # backward from reflexivity to give a direct equational proof of the goal.
    if fname == "ab.ivy":
        op, prev = next(reversed(neg.values()))
        assert prev[1] == prev[2]
        proof = "(Eq.refl " + lean(prev[1]) + ")"
        while op[0] != "input":
            assert op[0] == "paramod"
            _, fr, frpath, parent, path = op
            axis, *inner = list(map(int, path[1:]))
            op, f = neg[parent]
            pf = "(" + call(fr, {}) + ")"
            if frpath == ("2",):
                pf = "(" + pf + ".symm)"
            if inner:
                pf = (
                    "(congrArg (fun slot : L => "
                    + lean(replace(f[axis], inner, "slot"))
                    + ") "
                    + pf
                    + ")"
                )
            proof = (
                "(" + pf + ".trans " + proof + ")"
                if axis == 1
                else "(" + proof + ".trans " + pf + ".symm)"
            )
        n = "s" + str(count + 1)
        count += 1
        roots.append((wanted[f], n))
        definitions.append(
            (
                n,
                "private theorem "
                + n
                + " : "
                + lean(f[1])
                + " = "
                + lean(f[2])
                + " :=\n  "
                + proof
                + "\n",
            )
        )
print("nodes", len(definitions), "roots", dict(roots))
used = set(dict(roots).values())
# Remove steps used solely to close other search clauses.
out = []
for n, defn in reversed(definitions):
    if n in used:
        out.append(defn)
        used.update(re.findall(r"\bs\d+\b", defn))
print("reachable", len(out))
end = ""
names = dict(roots)
for n, s in specials:
    if n in names:
        f = expr(s)
        end += f"theorem {n} : {lean(f[1])} = {lean(f[2])} := {names[n]} q\n\n"
if set(names) != set(wanted.values()):
    raise RuntimeError("Proof did not establish every requested equation")
source = (
    prefix + "\n".join(reversed(out)) + "\n" + end + "end Doro.AssociatorCertificate\n"
)


def wrap(line):
    if len(line) <= 100:
        return line
    return textwrap.fill(
        line,
        width=97,
        subsequent_indent="      ",
        break_long_words=False,
        break_on_hyphens=False,
    )


result = "\n".join(wrap(line) for line in source.splitlines()) + "\n"
if args.check:
    if args.output.read_text() != result:
        raise RuntimeError("Regenerated Lean source differs")
    print("Regenerated Lean source matches")
else:
    args.output.write_text(result)
