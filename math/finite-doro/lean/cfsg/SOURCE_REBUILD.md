# Rebuilding the classification proof from source

The [earlier verification](README.md#end-to-end-verification) established
`Doro.Imported.finiteDoro_of_full_cfsg : Doro.FiniteDoro` with the usual three
Lean axioms. It used compiled upstream dependencies. This project adds two
checks with different trust boundaries.

* The **source build** begins with the pinned Lean 4.36.0 installation and
  empty build directories. It compiles the packages, including mathlib and
  TauCeti, and asks Lean's kernel to check the resulting declarations again.
* The **export checks** treat proof terms from the previous build as
  untrusted input. Separate checker processes reconstruct the exported
  declarations without the project libraries on their search path. This
  provides another test of the mathematics. An export check gives no credit
  toward the count of modules rebuilt from source.

## Source progress on 12 December 2026

The [independent catalogue check](CATALOGUE_REPLAY.md) passed on the
original proof with a higher-budget Rust checker and on the revised
certificates with the unmodified checker. It verifies the implication from the two upstream statements to finite Doro. The source
rebuild still has to verify the arguments to that implication.

The [current inventory](source-checks-2026-12-11/progress/progress.json)
separates compiled modules with complete imports from replayed modules.
See `inventory.union.closed` for the build and
`combined.required_replayed` for distinct required modules in completed
replays. The older `coverage` section covers only the six early runs.

The support and TauCeti checkpoints passed. After removing duplicates
with the six early runs, **11,846 of the 238,577 required modules** have
been replayed. These include 744 CFSG and Certificates modules. They
contain **720,323 theorem bodies** and zero axiom declarations. As in
LeanChecker, the worker skips unsafe and partial declarations (2,234).
The completed checkpoints have been reread and their object hashes
verified. The first 2,400-module sporadic batch started at 06:27:59 EST.

Coverage at 06:39:55 EST on 12 December 2026, including the ongoing
source builds in the middle column. The rows overlap.

| Graph | Required | Built with imports | Replayed |
| --- | ---: | ---: | ---: |
| Sporadic bound | 34,994 | 12,250 | 10,884 |
| Classification, including the bound | 238,532 | 13,303 | 11,801 |
| Both plus the other Doro imports | 238,577 | 13,348 | 11,846 |

* The clean mathlib and support checkpoint finished. Its 9,117 modules
  include 8,713 mathlib modules and 404 support modules. The kernel replay
  checked 465,961 theorem bodies with only the Lean toolchain as external
  base. The [support job](scripts/source-support.py) and main driver used
  the same worker and verified the same checkpoint hashes.
* All 1,985 TauCeti modules compiled. The first replay worker exited on
  signal 9 after 1,930 modules. The next module in replay order was
  `TauCeti.GroupTheory.SpecificGroups.CFSG.TypeB.Two.SpinAgreement`.
  With every imported private definition exposed, a separate run on this
  one module grew to 9.5 GB in just over a minute before I stopped it.
  All 15 theorem bodies checked in isolation against normal Lean module
  interfaces. The restarted driver checked 47,897 theorem bodies in the
  other 1,983 modules, followed by all 26 in the [two-module checkpoint](source-checks-2026-12-11/progress/TauCeti-spin.tsv).
  That checkpoint imported 5,826 public interfaces. Its two target
  modules supplied their full private declarations. No work from the
  interrupted run counts toward the totals.
* A [sixth replay](source-checks-2026-12-11/progress/early.tsv) of 220
  modules checked 171,985 theorem bodies, including 169,978 bodies in
  [85 additional modules](source-checks-2026-12-11/progress/additional-targets.txt).
  Removing overlap, the six runs cover **4,666 required modules**, including
  744 from CFSG and Certificates. Counting one additional support module,
  they contain 875,490 declarations and **431,998 theorem bodies**. The
  external base in every run consisted solely of the Lean installation.
* The [standalone check](source-checks-2026-12-11/progress/standalone.tsv)
  compiled and replayed all 118 local DoroPilot modules against the clean
  mathlib build. It checked 3,946 theorem bodies. The direct dependency
  audits for `Doro.finiteDoro_of_Q0` and `Doro.finiteDoro_of_cfsg`
  reached 36,787 and 49,875 constants respectively. Both terminated at
  exactly `propext`, `Classical.choice` and `Quot.sound`. The explicit
  hypotheses remain part of these two statements.

The [inventory script](scripts/source-status.py) checks the six logs,
the standalone sources and the contiguous sequence of completed
checkpoints. It validates names, order, predecessor hashes, completion
records and per-module counts, then removes overlaps. With `--objects`
it also rereads the compiled files. For a fresh snapshot, run

```sh
python3 -B scripts/source-status.py --objects --out .lake/source/progress-now
```

## First five replays at 20:23 EST on 11 December

At 20:23 EST the
[build inventory](source-checks-2026-12-11/coverage.json) showed **8,742**
required modules with complete products and imports. Five completed
single-batch kernel replays cover **4,581 of the 238,532 upstream modules**.
Of those, 659 belong to CFSG or Certificates. The rest come from TauCeti,
mathlib and support packages. Coverage of the sporadic bound is 4,466
of 34,994, including 544 of its 24,728 CFSG and Certificates modules.

The [replay receipts](source-checks-2026-12-11/results.json) count each
module once across the five runs. Including one extra native support module
(`Certificates.Data.CFSGNative`), the kernel processed 4,582 modules
containing 705,512 declarations, including **262,020 theorem bodies**.
There were zero axiom declarations in these modules. The kernel skipped
1,824 unsafe or partial declarations. Every run used only the Lean
installation as its external base. The table lists the individual runs,
which overlap.

| Selection | Modules | Theorem bodies | Direct axiom audit |
| --- | ---: | ---: | --- |
| First large snapshot | 4,068 | 241,949 | No named target |
| E₆ table | 152 | 1,448 | `tableOK_spec` |
| TauCeti | 2,159 | 140,284 | `frobeniusFixedSubring_inf` |
| Sporadic proof dependencies | 2,086 | 124,443 | `exists_conj_into_range`, `card_twisted_le` |
| Baby Monster and subgroup bounds | 158 | 2,025 | `CFSG.KBRoute.CJHe0.top` |

The first four named theorems each depend on exactly the usual three
axioms. The last uses only `propext`. The [replay controls](source-checks-2026-12-11/replay-controls.log)
exercise private imports, unexpected axioms, missing files, stale proof
terms and paths escaping the source build. All 14 checks passed.

A separate [test of modular imports](source-checks-2026-12-11/public-base.tsv)
repeated the 84 CFSG modules from the sporadic selection against public
interfaces. Lean exposes some theorems as axioms in this mode. An
independently generated theorem with the same name initially caused a
duplicate declaration error. The worker now checks that the signatures
match and verifies the new body under a fresh name. The 1,598 theorem
bodies in this test include six such duplicates. The declaration counts
agreed with the original full replay in every module. Both a mismatched
signature and a stale proof with the correct signature failed the controls.
The five full replays did not use the public-interface mode.

The [worker difference](source-checks-2026-12-11/initial-worker.diff) recovers
the exact earlier worker used for those five full replays. The change
affects only batches that use public interfaces. The test above used the
updated worker.

Neither `CFSG.classification_finite_simple_groups` nor
`CFSG.HardMathSupport.Timmesfeld.Proving.sporadicOuterLeTwo_holds`
has yet been replayed with all of its dependencies rebuilt from source.
The initial source builds and additional replays were in progress at this
snapshot. The scheduled checkpoints and the final step are separate
from the early replays above. To repeat the supplemental check of the standalone DoroPilot modules run
`python3 -B scripts/source-local.py --pilot` after mathlib has built. Its
conclusions have explicit hypotheses and it trusts the freshly compiled
mathlib imports. See `.lake/source/logs/pilot.log` and
`.lake/source/standalone/replay.tsv`.

## Independent checks of exported proofs

The previous build supplied the proof terms for these additional checks.
The [exporter and audit](scripts/source-export.py) check the target type
and the three axiom types. For the two Doro statements, the audit also
compared ten definitions and constructors with a fresh compilation of
[Statement.lean](../DoroPilot/Statement.lean). The
[control tests](source-checks-2026-12-11/export-controls.log) include an
invalid proof of an unchanged statement. Each of the four checkers
accepted the original and rejected that alteration.

| Export | Theorem records | Completed proof checks |
| --- | ---: | --- |
| Glauberman’s Z* | 58,193 | `leanchecker`, `leanchecker-paranoid`, `con-ron --verified` |
| Feit–Thompson | 80,709 | Same three |
| `Doro.finiteDoro_of_Q0` | 26,936 | Same three |
| `Doro.Imported.finiteDoro_of_catalogue` | 152,908 | [Independent Rust replay](CATALOGUE_REPLAY.md) |

The original proof passed with higher recursion, conversion and stack
limits. The stock checker accepted the proof with four certificate
computations broken into smaller steps. The [receipts](source-checks-2026-12-11/catalogue/results.json)
include the proof digest, the exact checker changes and a comparison of
all 57,991 dependencies of the statement against a clean reference.

The [binary hashes](source-checks-2026-12-11/toolchain.json) identify the
tools used. These checks establish statements about the exported terms.
They cannot certify the provenance of every exported definition.

## Scope of the source build

Lean's own header reader (`lean --deps-json`) parsed normal, private, public,
meta and `import all` edges. The census excludes modules shipped with the
compiler. The sporadic theorem is already a transitive dependency of
`CFSG.Statement`. Counts in the first two rows therefore overlap completely
on the smaller set.

| Required by | CFSG and Certificates | TauCeti | Mathlib | Support | Total |
| --- | ---: | ---: | ---: | ---: | ---: |
| Sporadic bound | 24,728 | 1,149 | 8,713 | 404 | 34,994 |
| Classification | 227,475 | 1,940 | 8,713 | 404 | 238,532 |
| Both plus local Doro imports | 227,475 | 1,985 | 8,713 | 404 | 238,577 |

The last graph has 1,452,112 distinct edges. Its longest import chain
contains 713 modules. The local final proof uses another 209 modules from
DoroPilot, DoroBridge and DoroIntegration before `Full.lean`.
These counts describe Lean imports. Lake can build extra targets for
tactics, native support and compiler infrastructure.

### Provenance

[The checkout script](scripts/source-checkout.py) checks the source archive
of [AxiomMath/CFSG at b74053f](https://github.com/AxiomMath/CFSG/tree/b74053fde8c09f763d5537cedc5270ef8a8676b0)
against the Git tree `75e04c8a17b37db252888804008907cc90e425b3`. It computes
each Git blob ID from its size and contents. Both the extraction pass and
a second read of all 265,495 files passed (17,072,035,475 bytes).
The 35,734 auxiliary files under CFSG and Certificates include both
`Fu/data/{W,w}.bin` and `Max2/data/{R4,r4}.bin` under
`CFSG/Certificates/Kernel/BabyMonster`. A case-sensitive APFS sparse bundle
under `.lake/source` preserves all four distinct names on this Mac.

[Package preparation](scripts/source-packages.py) checks out the exact ten
dependency commits from the CFSG manifest. It can reuse local Git source
objects. It never copies another build's `.lake`. The compiler search
path is restricted to the isolated build and Lean installation. The driver
uses `lake --no-cache`, disables Lake's local artifact cache and suppresses
mathlib download-on-update. Native tactics can compile from these sources.
The standard Lean installation, host compiler and build tools remain trusted.

## Run or resume

Use the `lean/DoroPilot/cfsg` directory and the pinned toolchain. A fresh
installation needs the pinned Git tree, network access for the sources,
and enough room for a large build. `fetch-cfsg.sh` prepares the sparse
source metadata. It does not run a proof build.

```sh
./scripts/fetch-cfsg.sh
python3 -B scripts/source-run.py --status
python3 -B scripts/source-run.py
```

If a driver is active, use only the status command. The driver takes an
exclusive lock. During the initial run it waits for the already started
source builds to exit, then checks all required targets with Lake. A fresh
run goes straight through preparation and the ordered build. The default
is ten Lean threads, adjustable with `SOURCE_THREADS`. The job uses the
local machine and may take days or longer. The source volume is mounted at
`.lake/source/volume` and build products are stored under `.lake/source/build`
on the host filesystem. Keep the image and build together. The driver checks
for at least 150 GiB of free host space before starting each new checkpoint.

[The driver](scripts/source-run.py) validates the topological order before
building. It first checks 9,117 mathlib and support modules, then 1,985
TauCeti modules. It prioritizes the sporadic bound, the other CFSG imports
of the Doro library, and finally the remaining classification proof.
At the default chunk size this gives **100 checkpoints**. For each one,
Lake builds the maximal targets. The driver checks the input files, runs
the [replay worker](scripts/SourceReplay.lean), verifies exact target
coverage and checks that the files have the same SHA-256 digests afterwards.
Completed checkpoints have a `replayed.json` record linked to their inputs,
previous checkpoint and log. Rerunning the driver verifies these records
and resumes incomplete work. Large, disposable Lean setup JSON files are
removed from completed CFSG chunks to conserve disk space.

The [local final step](scripts/source-local.py) generates the bridges again
from the complete source tree and compiles and replays the reachable local
library. It then checks the two root terms and the original `Full.lean`
with the earlier Lean scripts using only newly built artifacts. The
checker filenames and private relative paths are retained for compatibility.
All are isolated under `.lake/source/local`.
Only successful completion writes `.lake/source/finished.json`.
**The presence of an object file, a running job or a successful partial
replay does not establish this final result.**

### Inspect coverage

```sh
python3 -B scripts/source-run.py --plan
python3 -B scripts/source-deps.py --coverage -o .lake/source/all-deps
python3 -B scripts/test-source-replay.py
```

`--plan` and `--coverage` use the census files created during preparation.
The coverage report counts modules with complete artifacts and complete
imports. Kernel replay counts come from the separate replay receipts.
For a deliberate early stop use `--through support` or another checkpoint
name printed by `--plan`. The `--audit` option rereads the source and
validates checkpoint hashes, optionally through one named checkpoint.
Run it when the build is idle.

* The full run records per-stage inputs, compiler logs and replay receipts
  in `.lake/source/checks/`. The initial run's log is
  `.lake/source/logs/driver.log`.
* [source-progress.py](scripts/source-progress.py) can snapshot completed
  modules while the larger build runs. Its `--replay` mode checks the
  snapshot as one dependency-closed set and requires the only trusted base
  to be the Lean installation. Give each run a new `--out` directory.
* [The replay guide](scripts/SOURCE_REPLAY.md) describes the difference
  between this single-batch check and chunked replay. Within a chunk every
  selected module supplies the private theorem bodies. Other modules are
  imported from earlier stages. For modular CFSG targets and the two-module TauCeti checkpoint the worker can
  use exported interfaces of those dependencies, retaining private data
  along `import all` edges. The transitive axiom audit requires full bodies.
  The kernel skips unsafe and partial definitions, as in LeanChecker.
* [source-export.py](scripts/source-export.py) exports a separate closed
  theorem slice, checks the target signature and compares the actual axiom
  types against `Init`. For example, run
  `python3 -B scripts/source-export.py zstar --existing --checkers leanchecker`
  to repeat a check on an existing export. Omit `--existing` for a new
  export. The original exports and checker logs are under
  `.lake/source/exports/`. This directory is outside the source build's
  Lean search path.

### Repeat the early verification

The [target list](source-checks-2026-12-11/targets.txt) is the union of
the five completed runs. After the isolated build has produced these
modules, the following replays the union in one process and requests all
five audits. The combined run may encounter duplicate theorem names in
a different order. The two control suites are separate. The second one
also needs the integration package for its reference statements.

```sh
(
  . scripts/source-env.sh
  export LEAN_PATH="$(cat .lake/source/logs/path)"
  python3 -B scripts/source-replay.py --source-tree .lake/source \
    --modules source-checks-2026-12-11/targets.txt \
    --log .lake/source/logs/replication.tsv \
    --theorem CFSG.Assembly.E6FourCentChk.tableOK_spec \
    --theorem TauCeti.frobeniusFixedSubring_inf \
    --theorem CFSG.HardMathSupport.Timmesfeld.SporadicBalance.PcSylow.exists_conj_into_range \
    --theorem CFSG.HardMathSupport.Timmesfeld.LinearRank.card_twisted_le \
    --theorem CFSG.KBRoute.CJHe0.top
)
python3 -B scripts/test-source-replay.py
python3 -B scripts/test-source-export.py --references
```

To recompute the deduplicated counts from the original logs, run

```sh
patch -s -o .lake/source/logs/original-worker.lean scripts/SourceReplay.lean \
  < source-checks-2026-12-11/initial-worker.diff
python3 -B scripts/source-evidence.py --out .lake/source/evidence \
  --worker-used .lake/source/logs/original-worker.lean \
  .lake/source/logs/{e6,tau,sporadic,baby}-replay.tsv \
  .lake/source/snapshot1/replay.tsv
```

This verifies terminal success, the external base, module coverage,
totals and closure under the source import graph. The export section
includes only successful checker receipts matching the target and digest
of each audited export. The [upstream census](source-checks-2026-12-11/upstream.json),
[extended census](source-checks-2026-12-11/all.json) and
[package revisions](source-checks-2026-12-11/packages.log) record the inputs.
