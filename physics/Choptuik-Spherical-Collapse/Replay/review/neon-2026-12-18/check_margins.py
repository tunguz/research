"""Check Neon's row dispositions and independently reprice selected margins.

Python 3.11+, standard library only. The calculations start at the archived
column charges, exterior maxima, chart, transport budgets, axis interval and
signed multiplier. They do not validate the producers of these inputs.
"""
import argparse
import csv
from fractions import Fraction as Q
from hashlib import sha256
import io
import json
import lzma
from pathlib import Path


HERE = Path(__file__).resolve().parent
REVIEW = HERE.parent
LEDGER = HERE / "original/margins.csv"
LEDGER_SHA = "1f2224061fa17724ab06adb008a94f5daa88a2f3a121e578b0bfd809b8c74397"
# Saved and cold-run paths relative to review/ and --work, respectively.
RECORDS = {
    "finite": ("rt-reconstruction/finite", "rt/results/finite",
               "00072c79a1ed3bae4c9a39e38dfa7a43bfc9ad6b577de154ff48b6678ed999ff"),
    "join": ("rt-reconstruction/join", "rt/results/join",
             "140b1b492d341e01f7edee42d1fa821caac6c730438c6bb14897073406eb92aa"),
    "trial": ("trial-reconstruction", "turn/trial",
              "b66b49a16fa0f35319074ca88118bffffa486efaaa6131b5604530c94a2990bf"),
    "axis": ("return-reconstruction/axis", "return/output/axis",
             "55726bd77898dbe599dd03447f94f30ef99729975d29688f95f15be2ce38e776"),
    "gain": ("gain-reconstruction/closure", "gain/results/closure",
             "f27c590804ee10d8409e4c27454c41d3391b831376bec4acbd2fd43a83f96bb6"),
}
LAST = {"S1": 6, "S2A": 3, "S2B": 9, "S3": 3, "S4": 12, "S4P": 9,
        "S4N": 7, "S4C": 2, "S6": 2, "EXP": 4}
EXPECTED = {f"M-{group}-{i:02}" for group, n in LAST.items() for i in range(1, n+1)}
DIAGNOSTICS = {
    "M-S2A-03",  # alternate 512-cell mesh
    "M-S4-02",   # rounded multiplier 100.154
    "M-S4-11",   # rounded speed 3.30
    "M-S4P-05",  # mismatched phase leaves
    "M-S4P-09",  # rounded energy
    "M-S4N-03",  # whole-strip radius before last-face refinement
    "M-EXP-03",  # rounded multiplier tolerance
}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def pinned(path, expected):
    data = path.read_bytes()
    require(sha256(data).hexdigest() == expected, f"digest mismatch for {path}")
    return data


def dispositions(rows):
    seen = set()
    for row in rows:
        key = row["id"]
        require(key in EXPECTED and key not in seen, f"unexpected or duplicate row {key}")
        seen.add(key)
        failed = key in DIAGNOSTICS
        require(row["status"] == ("FAIL" if failed else "PASS"), f"unexpected status {key}")
        sign = -1 if failed else 1
        require(sign * Q(row["signed_slack"]) > 0, f"unexpected slack sign {key}")
    require(seen == EXPECTED, f"missing rows {sorted(EXPECTED - seen)}")


def audit_ledger(self_test):
    # The displayed operands in the CSV are rounded. Check dispositions here,
    # then recompute the corrections below from unrounded certificate inputs.
    data = LEDGER.read_bytes()
    rows = list(csv.DictReader(io.StringIO(data.decode("utf-8"), newline="")))
    dispositions(rows)
    require(sha256(data).hexdigest() == LEDGER_SHA, "archived margins.csv changed")
    print("Ledger classifications OK (50 PASS, seven named FAIL diagnostics)")
    if self_test:
        first = rows[0]
        bad = {
            "missing": rows[1:],
            "duplicate": rows + [first],
            "unknown": rows + [dict(first, id="M-EXTRA-01")],
            "unexpected failure": [dict(first, status="FAIL", signed_slack="-1")] + rows[1:],
            "wrong sign": [dict(first, signed_slack="-1")] + rows[1:],
            "missing diagnostic": [dict(r, status="PASS", signed_slack="1")
                                   if r["id"] == "M-EXP-03" else r for r in rows],
        }
        for label, altered in bad.items():
            try:
                dispositions(altered)
            except ValueError:
                continue
            raise ValueError(f"accepted invalid ledger ({label})")
        print(f"Rejected all {len(bad)} in-memory ledger mutations")


def margin(label, difference, negative=False):
    # Only the human-readable display is rounded.
    require(difference < 0 if negative else difference > 0, label)
    print(f"{label:<51} {float(difference):+.12e}")


def stage_one(folder, finite, join):
    # Recompute both passes over low columns and high sectors. An exterior
    # sector has identity mass 1 and the weight of its input field.
    for system, weights, sectors, count, height, boxes, low_cap, high_cap, norm_cap in (
        ("primary", (20, 60, 6, 25), (1, 2, 2, 3, 3, 4, 4), 34887, 93297, 6454,
         ".457786", ".924048", "318.797"),
        ("sharp", (1, 1), (1, 2, 2), 2925, 17355, 2446, ".513365", ".794832", "13.054"),
    ):
        meta = finite["systems"][system]
        recorded = join["inverse"][system]
        require(meta["columns"] == meta["independent_row_comparisons"] ==
                recorded["low_columns"] == count and meta["output_rows"] == height, system)
        raw = lzma.decompress(pinned(folder / f"{system}.csv.xz", meta["ledger"]))
        require(sha256(raw).hexdigest() == meta["inputs_and_outputs"]["columns.csv"], system)
        columns = []
        for row in csv.DictReader(io.StringIO(raw.decode("ascii"))):
            h, p, den = (int(row[k]) for k in ("H", "p", "den"))
            require(int(row["i"]) == len(columns) and 1 <= int(row["field"]) <= len(weights)
                    and weights[int(row["field"])-1] == h and den == h * 2**(50+p), system)
            defect = Q(sum(int(row[k]) for k in ("product", "compression", "matrix")), den)
            columns.append((h, Q(int(row["mass"]), 2**p), defect))
        require(len(columns) == count, system)
        low = max(d for h, mass, d in columns)
        require(low == Q(meta["low_defect"]) <= Q(recorded["low_max"]), system)
        exterior = join["exterior"][system]
        require(sum(r["boxes"] for r in exterior.values()) == boxes, system)
        keys = "abcdefg" if system == "primary" else "zho"
        require(set(keys) == set(exterior), system)
        high = [(weights[f-1], Q(1), Q(exterior[k]["defect"]))
                for k, f in zip(keys, sectors, strict=True)]
        columns.extend(high)
        require(all(0 <= d < 1 and mass > 0 for h, mass, d in columns), system)
        fixed = max(mass / (h * (1-d)) for h, mass, d in columns)
        norm = max(mass + h*d*fixed for h, mass, d in columns)
        require(norm == max(Q(r["exact"]) for r in recorded["components"])
                <= Q(recorded["two_pass"]), system)
        require(max(d for h, mass, d in high) <= Q(recorded["high_max"]), system)
        print(f"{system}  {count} columns x {height} rows, {boxes} rectangles")
        for name, cap, field in (("low", low_cap, "low_max"), ("high", high_cap, "high_max"),
                                 ("two-pass inverse", norm_cap, "two_pass")):
            margin(f"{system} {name} to {cap}", Q(cap) - Q(recorded[field]))


def trial_cost(folder, trial, gain):
    chart = json.loads(pinned(folder / "chart.json", trial["evidence_sha256"]["chart.json"]))
    row = trial["conditional_on_transport"]
    errors = row["terminal_hypotheses"]
    require(set(errors) == {"U", "Uy", "V", "Vy"}, "four transport budgets")
    unit = trial["chart_denominator"]
    delta = Q(gain["trial"])
    require(unit == 2**320 and delta == Q("6.104e-16"), "trial units")
    # Both corrections use the rounded terminal hypotheses of certificate.json.
    for variant, v_key, cap in (("ordinary", "V", "6.103125e-16"),
                                ("combined", "V_combined", "6.101761e-16")):
        total = Q(chart["nominal"][1], unit)
        for name, err in errors.items():
            total += Q(err) * Q(chart["gains"][v_key if name == "V" else name], unit)
        require(total == Q(row[variant+"_upper"]) and 0 < total < Q(cap), variant)
        margin(f"{variant} trial to delta", delta-total)


def log_bounds(mu):
    # log(mu) = 4 log(3) + log(mu/81). For 1 <= x <= 3 the atanh
    # parameter is at most 1/2. Bound the positive tail by a geometric sum.
    def small(x):
        z = (x-1)/(x+1)
        require(0 <= z <= Q(1, 2), "log range")
        partial = sum(2*z**k/k for k in range(1, 180, 2))
        return partial, partial + 2*z**181/(181*(1-z*z))
    return tuple(4*a+b for a, b in zip(small(Q(3)), small(mu/81)))


def exponent_and_window(trial, gain, axis):
    t_unit = axis["rt_parameter_units"]
    require(t_unit == 2**400, "duration units")
    t0, t1 = (Q(k, t_unit) for k in axis["rt_parameters"]["T"])
    signed = gain["signed"]["growing"]
    mu0, mu1 = Q(signed["mu_lower"]), Q(signed["mu_upper"])
    m = Q(trial["trial_m"])
    require(m-mu0 == mu1-m == Q(signed["shift"]) < Q("3.5145e-14"), "signed shift")
    require(Q("1.7227262011139106749857559727881918622210") < t0 <= t1
            < Q("1.7227262011139106749857559727881918622211"), "duration")
    g0, g1 = Q(".3739607160125740501777636897"), Q(".3739607160125741071499643380")
    margin("lower gamma endpoint", t0/log_bounds(mu1)[1] - g0)
    margin("upper gamma endpoint", g1 - t1/log_bounds(mu0)[0])
    # The opposite log endpoints prove the coarser inputs are insufficient.
    radius = Q("3.5145e-14")
    t = Q("1.72272620111391")
    for label, a, b, lo, hi in (
        ("rounded multiplier", t0, t1, m-radius, m+radius),
        ("rounded duration", t-Q("1e-14"), t+Q("1e-14"), mu0, mu1),
    ):
        margin(f"diagnostic {label}, lower", a/log_bounds(hi)[0] - g0, negative=True)
        margin(f"diagnostic {label}, upper", g1 - b/log_bounds(lo)[1], negative=True)
    for sign, cap, endpoint, floor in (("+", ".0003322", "3.11e-90", "1.55e-9"),
                                       ("-", ".0003624", "3.39e-90", "2.93e-7")):
        price = (1+Q("1.12e-15"))*Q(endpoint)
        slack = Q(cap) - price*mu1**43
        require(slack > Q(floor), "step 43 " + sign)
        margin("step 43 " + sign, slack)
        margin("diagnostic 100.154, step 43 " + sign,
               Q(cap) - price*Q("100.154")**43, negative=(sign == "+"))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, help="expanded cold rebuild, e.g. tmp/whole-audit-repeat")
    parser.add_argument("--self-test", action="store_true", help="inject six invalid ledger variants")
    args = parser.parse_args()
    audit_ledger(args.self_test)
    folders, docs = {}, {}
    for key, (saved, cold, digest) in RECORDS.items():
        folders[key] = args.work / cold if args.work is not None else REVIEW / saved
        docs[key] = json.loads(pinned(folders[key] / "certificate.json", digest))
    print("Signed slacks (display rounded, negative diagnostics expected)")
    stage_one(folders["finite"], docs["finite"], docs["join"])
    trial_cost(folders["trial"], docs["trial"], docs["gain"])
    exponent_and_window(docs["trial"], docs["gain"], docs["axis"])
    print("PASS selected comparisons against pinned certificates")


if __name__ == "__main__":
    main()
