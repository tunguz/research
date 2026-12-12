# Round 11 — Line 6 (`round11/lit_and_paper/`): Dec 2026 Literature Refresh & Consolidated Exact-Theorem Manuscript

This folder contains the two Round 11 Line 6 deliverables plus their machine-checked zero-float registry and standalone stock-Python-3.9 stdlib verifier:

1. **External Literature Refresh (as of 2026-12-09):**
   - `LITERATURE_REFRESH.md` + `results/literature_refresh_r11.json` (`16` entries: `11` reconfirmed core refs from Round 2 + `5` newly surfaced 2025–2026 papers, strictly labeled `[literature]`).
   - **Verdict:** No new `< 45` two-qutrit game and no new exclusion of `5×8`, `6×7`, `4×10`, or `4×11` indexed through 2026-12-09 (`0` `arXiv:2612.*` hits). Maps every external claim against our stronger Rounds 1–10 exact theorems with explicit search-horizon and secondary-attribution caveats.
2. **Publication-Ready Consolidated Exact-Theorem Manuscript & Machine-Checked Registry:**
   - `CONSOLIDATED_THEOREMS.md`: Cohesive referee-ready manuscript consolidating all **`35` machine-checked `[exact]` theorems** across Rounds 1–10 (Sections I–VII, Notation/Definitions, exact bound progression table, Open Problems, and Referee Replay Guide).
   - `certs/theorem_registry_r11.json` (zero float literals): Binds every one of the `35` theorems (`THM-U01..THM-P04`) to its exact frozen certificate & verifier file path(s), exact 64-hex SHA-256 digest(s), exact byte size(s), exact manifest pointer(s) across all `38` frozen prior `SHA256SUMS` manifests (`884/884` files), exact rational constants (`[num, den]` integer pairs), and exact replay commands.
3. **Standalone Verification & Hostile Controls (`verify_lit_and_paper_r11.py`, `verify_all.sh`):**
   - Stock `/usr/bin/python3 -B` (Python 3.9+ stdlib only, zero float literals, zero `float()`/`complex()`, refuses `-O`/`PYTHONOPTIMIZE=1`/`--bogus`, `0` unused defs).
   - Live-verifies all `884/884` frozen prior SHA-256 entries (`38` manifests) + frozen `RESULTS.md` (`80,910 B`, preserved `[:69770]` & `[:60774]`) & `HANDOFF.md` (`27,349 B`), all `35` registry theorems & cross-theorem exact `Fraction` orderings, bijective `CONSOLIDATED_THEOREMS.md` (`35/35`) and `LITERATURE_REFRESH.md` (`16/16`) ID bindings, and **`34/34` non-vacuous built-in hostile negative controls** (with positive baselines + `must_contain` reason matching).
   - The [round-twelve audit](../../round12/README.md) records identity and scope checks for each entry.
   - Emits zero-drift summary `results/lit_and_paper_summary_r11.json`.

**Replay command (`~1.5 s` sandboxed):**
```bash
cd /Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round11/lit_and_paper && bash verify_all.sh
```
