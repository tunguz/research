# Independent kernel replay on a source build

Run from the CFSG integration workspace with the pinned Lean 4.36.0 toolchain.
Use an isolated source build's own `LEAN_PATH`. These scripts never call Lake
or retrieve artifacts. Run the controls with `python3 -B scripts/test-source-replay.py`.

```sh
export LEAN_PATH="$(cat .lake/source/logs/path)"
python3 -B scripts/source-replay.py --source-tree .lake/source \
  --modules "$TARGET_LIST" --log "$RUN_LOG"
```

A list contains one dotted Lean module name per line. Use the **full
dependency closure outside the toolchain** for the strongest check.
Alternatively, `--root DIR` checks all existing objects in a namespace
directory such as `lib/lean/Mathlib`, including its sibling `Mathlib.olean`
when present. This option cannot detect modules that have yet to build.
Both input options may be repeated.

## What the result means

* [The driver](source-replay.py) orders selected modules by their compiled
  import headers. [The Lean worker](SourceReplay.lean) requires full private
  data for modular targets, including theorem proofs. It excludes every
  target from the trusted import environment, rejecting accidental reimports.
  It adds the selected declarations in dependency order through Lean's
  `Kernel.Environment.replay`. This is a second check with the same Lean
  kernel implementation. It follows the bundled LeanChecker treatment of
  unsafe and partial definitions, counting them separately and skipping them.
  It also checks duplicate generated theorem bodies under fresh names.
* A successful replay confirms that the declarations check relative to
  the trusted base and any axioms. It does not rule out a new axiom.
  Add `--theorem NAME` to trace a selected conclusion from kernel expressions
  to its terminal axioms and reject anything outside `propext`,
  `Classical.choice`, and `Quot.sound`. This check uses the real proof bodies
  instead of precomputed exported axiom summaries.
* `--source-tree DIR` checks the real paths of every selected artifact and
  every imported region. They must be under that directory, with Lean's
  own library allowed for external imports. This verifies artifact location.
  Build provenance still requires a clean source build, disabled artifact
  downloads, and a stable build tree while replay is running.
* `--batch-size N` starts a fresh process for each topological slice.
  A batch trusts all dependencies outside itself, including modules replayed
  earlier. Use it when a single replay is too large. Sparse selections can
  cause a dependency to reimport a target. A dependency-closed list or
  a smaller batch addresses this.
* `--public-base` uses ordinary modular interfaces for external dependencies.
  It respects nonpublic imports of targets and follows `import all` through
  private dependencies. Lean checks the resulting module set and import
  levels against the plan. No IR or imported tactics are needed. This
  mode is for **modular targets** with a large external closure. The target
  terms are always replayed in full. Ordinary external theorem declarations
  may be proof-erased, so the result is relative to their trusted interfaces.
  Neither a split replay nor this mode supports `--theorem`.

## Reading a log

Require a zero exit status and a terminal `SUCCESS` line. The log is
overwritten at the start of a planned run. Preserve each run separately.

| Row | Interpretation |
|---|---|
| `PLAN` | Selected module, resolved path, mode, selected direct imports |
| `BASE` | Number of trusted external modules in the batch |
| `ORIGIN` | External artifact part counts under the source tree and Lean installation, then trusted module counts per namespace |
| `PUBLIC_BASE` | Ordinary and private interface counts in reduced mode |
| `OK` | Module, total declarations, theorems, axioms, skipped unsafe or partial declarations, duplicate theorem bodies |
| `AUDIT` | Conclusion, reachable declaration count and terminal axiom set |
| `DONE` | Number of targets in one successful batch |
| `SUCCESS` | Totals across all batches |

In a single dependency-closed replay with `--source-tree`, the first
`ORIGIN` count should be zero and only toolchain namespaces should remain.
