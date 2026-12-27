"""Compare saved endpoint joins and complete scoped source inventories with the archived receipt."""
import json
from pathlib import Path
import runpy

base = Path(__file__).resolve().parent / "review/whole-reconstruction-audit"
audit = runpy.run_path(str(base / "joins.py"))
certificate = json.loads((base / "certificate.json").read_bytes())
for field, function, count in (("sources", "source_scope", 24), ("joins", "exact", 6)):
    observed = audit[function]()
    if len(observed) != count or observed != certificate[field]:
        raise ValueError(f"Archived {field} differ from the reconstructed {field}")
    print(f"Matched {count} archived {field} groups")
