"""Static inventory of the two original CLMX trees. Never invokes Lean, Lake or Git."""

from collections import Counter
from graphlib import TopologicalSorter
from hashlib import sha256
import json
from pathlib import Path
import re
import sys


PROOF = "99eaebdf0dac9b6c61c2341c99defe02675509fdcc538f698b7207ea396e176b"
MODEL = "bd043ff32ee788570b76a2eaac22b96729fddd8f0bee3236df89b5b4206cab53"
NS = "QFTModel.Ising3D.QuantumFieldTheory.ScaleAndConformalCovariance"
TARGET = NS + ".exists_unique_cft_limit"
CHALLENGE = NS + ".Challenge"
SOLUTION = "UniqueCFT.Comparator.Unique"
EXTERNAL = {"Mathlib", "Init", "GeneralResults", "SchwartzNuclear", "GaussianField"}


def files(root, top=True):
    for path in root.iterdir():
        if path.is_symlink():
            raise ValueError(f"symlink: {path}")
        if top and path.name in (".lake", ".git"):
            continue
        if path.is_dir():
            yield from files(path, False)
        elif path.is_file():
            yield path
        else:
            raise ValueError(f"unexpected file: {path}")


def inventory(root, expected):
    digest = sha256()
    sources = {}
    for name in sorted(path.relative_to(root).as_posix() for path in files(root)):
        data = (root / name).read_bytes()
        digest.update(name.encode() + b"\0" + sha256(data).digest())
        if name.endswith(".lean"):
            # The srcDir settings in the two pinned lakefile.toml files.
            parts = Path(name).with_suffix("").parts
            start = {"vendor": 2, "support": 1}.get(parts[0], 0)
            mod = ".".join(parts[start:])
            if mod in sources:
                raise ValueError(f"duplicate module: {mod}")
            sources[mod] = data.decode()
    print(f"{root}: {len(sources)} Lean files, tree digest {digest.hexdigest()}")
    if digest.hexdigest() != expected:
        raise ValueError("wrong source snapshot or extra files")
    return sources


# This covers the comment and string forms in the pinned files. It is not a Lean parser.
TOKEN = re.compile(r'/-|--[^\n]*|"(?:\\.|[^"\\])*"')
BLOCK = re.compile(r"/-|-/")
IMPORT = re.compile(r"^(?:public )?import (?:all )?([\w.]+)$", re.M)
FLAG = re.compile(
    r"\b(?:sorry|sorryAx|admit|axiom|axioms|unsafe|opaque|partial|native_decide|ofReduceBool|"
    r"ofReduceNat|bv_decide|implemented_by|extern|initialize|builtin_initialize|"
    r"meta|elab|elab_rules|macro|macro_rules|syntax|run_cmd|run_tac|run_elab|addDecl|"
    r"setEnv|modifyEnv|evalTactic|export)\b|#eval\b|\+native\b"
)


def strip(text):
    pieces, pos = [], 0
    while (m := TOKEN.search(text, pos)):
        pieces.append(text[pos:m.start()])
        pos = m.end()
        depth = int(m[0] == "/-")
        while depth:
            delimiter = BLOCK.search(text, pos)
            if not delimiter:
                raise ValueError("unclosed comment")
            depth += 1 if delimiter[0] == "/-" else -1
            pos = delimiter.end()
        pieces.append(" " + "\n" * text.count("\n", m.start(), pos))
    return "".join(pieces) + text[pos:]


def closure(graph, root):
    seen, todo = set(), [root]
    while todo:
        mod = todo.pop()
        if mod not in seen:
            seen.add(mod)
            todo.extend(graph[mod])
    return seen


def scan(proof, model, details=False):
    src, statement = inventory(proof, PROOF), inventory(model, MODEL)
    both = src | statement
    if len({s.casefold() for s in both}) != len(src) + len(statement):
        raise ValueError("module collision")
    if json.loads((proof / "comparator.json").read_text()) != {
        "challenge_module": CHALLENGE, "solution_module": SOLUTION,
        "theorem_names": [TARGET], "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
    }:
        raise ValueError("wrong comparator target or axiom list")

    def signature(mod):
        return both[mod].split("theorem exists_unique_cft_limit ")[1].split(":= by")[0]

    if signature(SOLUTION) != signature(CHALLENGE):
        raise ValueError("different theorem headers")
    graph, flags, options, external = {}, [], Counter(), set()
    for mod, raw in both.items():
        code = strip(raw)
        edges = set(IMPORT.findall(code))
        if len(edges) != len(re.findall(r"\bimport\b", code)):
            raise ValueError(f"unparsed or duplicate import in {mod}")
        graph[mod] = edges & both.keys()
        for edge in edges - both.keys():
            if edge.partition(".")[0] not in EXTERNAL:
                raise ValueError(f"missing local import: {edge}")
            external.add(edge)
        options.update(re.findall(r"\bset_option\s+(\S+)", code))
        for hit in FLAG.finditer(code):
            flags.append((mod, code.count("\n", 0, hit.start()) + 1, hit[0]))

    TopologicalSorter(graph).prepare()  # Reject a cycle in the local import graph.
    used = closure(graph, SOLUTION)
    reference = closure(graph, CHALLENGE)
    if CHALLENGE in used or reference - {CHALLENGE} - used or reference & src.keys():
        raise ValueError("unexpected challenge dependencies")
    print("Solution closure:", len(used & src.keys()), "proof,", len(used & statement.keys()), "model")
    print("Challenge closure including template:", len(reference))
    print("Additional solution-side model modules:", sorted((used & statement.keys()) - reference))
    print("External modules by root:", dict(sorted(Counter(s.split(".")[0] for s in external).items())))
    print("Options:", dict(sorted(options.items())))
    print("Lexical hits:", dict(sorted(Counter(token for _, _, token in flags).items())))
    for mod, line, token in sorted(flags):
        if token in {"admit", "axioms"} and not details:
            continue
        print(f"{mod}:{line} {token}" + (" (outside solution closure)" if mod not in used else ""))
    print("Static inventory only. No proof terms checked.")


if __name__ == "__main__":
    args = [Path(arg) for arg in sys.argv[1:] if arg != "--details"]
    if len(args) not in (1, 2):
        raise SystemExit("usage: clmx_scan.py PROOF_ROOT [MODEL_ROOT] [--details]")
    proof = args[0]
    model = args[1] if len(args) == 2 else proof / ".lake/packages/three_dimensional_ising_model"
    scan(proof, model, "--details" in sys.argv)
