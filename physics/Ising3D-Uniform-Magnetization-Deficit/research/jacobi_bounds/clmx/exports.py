"""Compile the challenge independently and export Lake's exact comparator targets."""
from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import subprocess
import tempfile

WORK = Path(__file__).resolve().parents[3] / ".tools/clmx"
PROOF = WORK / "proof"
PKGS = PROOF / ".lake/packages"
STMT = PKGS / "three_dimensional_ising_model"
OUT = WORK / "evidence"
BASE = "QFTModel.Ising3D.QuantumFieldTheory.ScaleAndConformalCovariance"
TARGET = BASE + ".exists_unique_cft_limit"
AXIOMS = ["propext", "Quot.sound", "Classical.choice"]
# Lean 4.37.0-rc1, Lake/CLI/Check.lean, builtinTargets and primitiveTargets
BUILTINS = ["Quot", "Quot.mk", "Quot.lift", "Quot.ind"]
PRIM = """Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble
Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat
List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam""".split()
EXPECTED = {"challenge_module": BASE + ".Challenge", "solution_module": "UniqueCFT.Comparator.Unique",
            "theorem_names": [TARGET], "permitted_axioms": AXIOMS}


def lean_env():
    env = os.environ.copy()
    env["LEAN_PATH"] = (WORK / "lp").read_text().strip()
    env["LEAN_ABORT_ON_PANIC"] = "1"
    return env


def challenge():
    out = Path(tempfile.mkdtemp(prefix="statement-olean-", dir=WORK))
    env = lean_env()
    paths = [p for p in env["LEAN_PATH"].split(os.pathsep)
             if p and not p.startswith((str(STMT), str(PKGS / "GaussianField"),
                                        str(PROOF / ".lake/build")))]
    env["LEAN_PATH"] = os.pathsep.join([str(out), *paths])
    print("Isolated statement LEAN_PATH:", env["LEAN_PATH"], flush=True)
    seen = set()

    def compile_one(name):
        if name in seen:
            return
        src = Path(name.replace(".", "/") + ".lean")
        for dep in re.findall(r"^(?:public )?import (QFT[\w.]+)", (STMT/src).read_text(), re.M):
            compile_one(dep)
        dest = out / src.with_suffix(".olean")
        dest.parent.mkdir(parents=True, exist_ok=True)
        print("Checking", name, flush=True)
        subprocess.run(["lean", "-j2", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
                        "-o", dest, src], cwd=STMT, env=env, check=True)
        seen.add(name)

    compile_one(EXPECTED["challenge_module"])
    print(f"Compiled {len(seen)} statement modules.", flush=True)
    return env


def export(kind):
    if json.loads((PROOF / "comparator.json").read_text()) != EXPECTED:
        raise ValueError("The comparator target, axiom policy or configuration changed")
    env = challenge() if kind == "challenge" else lean_env()
    if kind in ("challenge", "solution"):
        module = EXPECTED[kind+"_module"]
        roots = [TARGET]
    else:
        env["LEAN_PATH"] = str(WORK / "local") + os.pathsep + env["LEAN_PATH"]
        module, roots = {
            "reference": ("FieldStatement", ["Ising3D.expected_isotherm"]),
            "isotherm": ("Isotherm", ["Ising3D.powers_of_ratio"]),
            "field": ("MagneticExponent", ["Ising3D.critical_isotherm_exponent",
                                          "Ising3D.magnetic_exponent"]),
        }[kind]
    dest = OUT/(kind + ".jsonl")
    OUT.mkdir(exist_ok=True)
    with dest.open("wb") as f:
        subprocess.run(["leanexport", module, "--", *BUILTINS,
                        *roots, *AXIOMS, *PRIM], cwd=OUT, stdout=f, env=env, check=True)
    with dest.open("rb") as f:
        print("SHA-256",hashlib.file_digest(f,"sha256").hexdigest(),dest.name, dest.stat().st_size)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("kind", choices=["challenge", "solution", "isotherm", "field", "reference"])
    export(parser.parse_args().kind)
