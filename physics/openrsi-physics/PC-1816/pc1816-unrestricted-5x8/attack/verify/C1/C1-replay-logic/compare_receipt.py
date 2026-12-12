#!/usr/bin/env python3
"""Compare fresh replay outputs (logs/*.json) with followup/exact-results.json.

Checks, for each receipt section:
  * dict equality after json.loads (semantic identity), and
  * text identity: the replay's stdout equals json.dumps(section, indent=2) + newline,
    i.e. the receipt section is a verbatim re-serialisation of the script output.
Also lists receipt keys NOT produced by the three claimed scripts.
Usage: python3 -B compare_receipt.py
"""
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
LOGS = HERE / "logs"
RECEIPT = HERE.parents[3] / "followup" / "exact-results.json"


def load(name):
    text = (LOGS / name).read_text()
    return text, json.loads(text)


def main():
    receipt = json.loads(RECEIPT.read_text())
    report = {"receipt": str(RECEIPT), "receipt_top_keys": sorted(receipt)}
    pairs = [
        ("maximally_entangled_22_basis_library", "check_eisenstein_products.sys39.json"),
        ("real_analogue_upper_bound", "verify_real_analogue_witness.sys39.json"),
        ("real_analogue_lower_bound", "verify_real_analogue.sys39.json"),
    ]
    rows = []
    for key, log in pairs:
        text, out = load(log)
        sec = receipt[key]
        rows.append({
            "receipt_key": key, "replay_log": log,
            "dict_equal": out == sec,
            "text_equal_to_dumps_indent2": text == json.dumps(sec, indent=2) + "\n",
            "keys_only_in_receipt": sorted(set(sec) - set(out)),
            "keys_only_in_replay": sorted(set(out) - set(sec)),
        })
    report["claimed_three_scripts"] = rows
    metric_logs = ["metric4_distinct.json", "metric4_coinc.json",
                   "metric5_distinct.json", "metric5_coinc.json"]
    metric_out = [json.loads((LOGS / m).read_text()) for m in metric_logs]
    report["metric_graph_obstructions_equal_in_order"] = metric_out == receipt["metric_graph_obstructions"]
    report["receipt_keys_not_from_the_three_scripts"] = sorted(
        set(receipt) - {k for k, _ in pairs})
    report["receipt_python_field"] = receipt.get("python")
    report["all_three_dict_equal"] = all(r["dict_equal"] for r in rows)
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
