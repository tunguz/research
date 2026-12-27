"""Run the complete finite Arb audit at all three declared precisions."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys

import flint

HERE = Path(__file__).resolve().parent
if not __package__:
    sys.path.insert(0, str(HERE.parent))
from arbcheck import differential as checks
from arbcheck import raw_cases as inputs


def run():
    profile = inputs.profile()
    nu, f2, f4 = inputs.read_rt()
    t = inputs.finite_probe(f4)
    precisions = [384,416,448]
    previous = None
    for bits in precisions:
        with flint.ctx.workprec(bits):
            audit = checks.Audit()
            checks.scalar_checks(audit)
            checks.matrix_intervals(audit)
            checks.polynomial_checks(audit,profile)
            checks.transform_checks(audit,profile)
            checks.nonlocal_checks(audit,profile)
            inputs.chart_constants(audit,nu,f2)
            inputs.ray_cases(audit,nu,t,f2,f4)
        digest = audit.references.hexdigest()
        if previous is not None and previous != (audit.count, digest):
            raise ArithmeticError("reference changed between precisions")
        previous = (audit.count, digest)
        print(f"{bits} bits, {audit.count.total()} inclusions",flush=True)
    return {
        "status": "PASS_FINITE_ARB_CONTROLS",
        "scope": "Only the challenged expressions. No theorem or general library guarantee.",
        "flint": flint.__FLINT_VERSION__,
        "python_flint": flint.__version__,
        "source_sha256": {p: sha256((HERE/p).read_bytes()).hexdigest()
                          for p in ("build.py","__init__.py","integer_oracle.py",
                                    "differential.py","raw_cases.py")},
        "uncompressed_rt_sha256": inputs.RT_HASH,
        "degree_192_profile_sha256": inputs.PROFILE_HASH,
        "probe_x": [str(x) for x in inputs.X_VALUES],
        "finite_axis_probe_time": str(t),
        "reference_sha256_per_precision": digest,
        "precision_bits": precisions,
        "inclusions_per_precision": dict(audit.count),
        "total_inclusions": audit.count.total()*len(precisions),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path,required=True)
    dest = parser.parse_args().out/"certificate.json"
    if dest.resolve() == (HERE/"certificate.json").resolve():
        raise ValueError("use a separate output directory")
    result = run()
    dest.parent.mkdir(parents=True,exist_ok=True)
    dest.write_text(json.dumps(result,indent=2,sort_keys=True)+"\n",encoding="ascii")
    print(result["status"],result["total_inclusions"],dest)


if __name__ == "__main__":
    main()
