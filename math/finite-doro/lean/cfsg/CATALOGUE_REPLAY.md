# Independent verification of the finite Doro catalogue implication

12 December 2026

**Both independent replay runs passed.** The Rust checker con-ron
accepted the original proof with three resource limits raised. The
stock executable bundled with Lean 4.36.0 then accepted the same
[catalogue theorem](DoroIntegration.lean) with four certificate
computations split into smaller steps. Both runs used the same checker
implementation.

| Input | Executable | Checks completed | Declaration records accepted |
| --- | --- | ---: | ---: |
| [Original export](source-checks-2026-12-11/catalogue/modified-original.log) | Raised limits | 205,983 / 205,983 | 207,969 |
| [Revised certificates](source-checks-2026-12-11/catalogue/stock-literals.log) | Unmodified | 206,165 / 206,165 | 208,151 |

Both runs checked

```lean
Doro.Imported.finiteDoro_of_catalogue :
  TauCeti.ClassificationStatement.{0} → Doro.Imported.SporadicBound → Doro.FiniteDoro
```

In words, given the list of finite simple groups and the bound of two
on the order of each sporadic simple group's outer automorphism group,
a finite Moufang loop with trivial nucleus has trivial commutant.
The two hypotheses are explicit arguments. The only axiom declarations
in the export are `propext`, `Classical.choice` and `Quot.sound`.

The [unconditional Lean proof](scripts/Full.lean) uses compiled dependencies
to supply these arguments. The [fresh source rebuild](SOURCE_REBUILD.md)
must still check the proofs of the two arguments and reassemble that
last theorem. None of the export runs adds modules to its coverage.

## The unmodified proof

[Original run](source-checks-2026-12-11/catalogue/modified-original.log) ·
[Receipts](source-checks-2026-12-11/catalogue/results.json) ·
[Exact patch](source-checks-2026-12-11/catalogue/high-fuel.patch)

The input was a 2,794,559,431-byte Lean 4.36.0 export from the earlier
build. Its SHA-256 digest is
`43427b278aede95d682f4821cc0cf044aaf6b0df365495b84286764da10f705a`.
I repeated the export and obtained byte-for-byte identical proof and
audit files. The checker reads the terms as untrusted data and works outside the
project's Lean search path. The log ends with acceptance of **207,969
declaration records**, including **152,908 theorems**. The checker
generated 30 additional records for `Lean.Syntax`, installed all 207,999
records and completed **205,983 of 205,983** pending checks in about 28
minutes. The counts refer to different phases of one run.

The original executable ran out of recursion budget on the 505,440
nested list constructors in `CertificateChecks.KernelMisc.TitsText.chars`
at [installation step 195,055](source-checks-2026-12-11/catalogue-con-ron.log).
Raising only the recursive limit and stack moved the stop to the loop
for definitional equality in `TitsText.allHR`. The successful run used
con-ron commit `cb54c9a4e5f604a678b0230f96b8358b9fd73c82`, built with
Cargo's locked dependencies. Only three numeric constants changed.

| Resource | Original | Successful run |
| --- | ---: | ---: |
| Recursive check budget | 100,000 | 2,000,000 |
| Definitional equality loop budget | 100,000 | 50,000,000 |
| Worker stack reservation | 1 GiB | 32 GiB |

Both successful runs used `--verified` for con-ron. The raised-limit executable
[accepted a valid proof](source-checks-2026-12-11/catalogue/positive.log)
and [rejected a corrupted proof of the same type](source-checks-2026-12-11/catalogue/negative.log).
No inference rule, declaration or proof term was changed for this run.
The upstream refinement proof refers to specific fuel constants. I have
not proved its transfer to this locally modified executable.

## What connects the export to the intended theorem

1. [The signature audit](scripts/source-export.py) resolves numeric
   references in the actual theorem type. It checks the three axiom types
   against `Init` and ten Doro definitions and constructors against
   [Statement.lean](../DoroPilot/Statement.lean), including the loop laws.
2. [The premise audit](scripts/check-catalogue-inputs.py) compares the
   types and bodies of [five definitions](scripts/CheckCatalogueInputs.lean)
   for the list, inner automorphisms, outer automorphisms, the sporadic
   bound and its abbreviation.
3. [The clean reference](scripts/CleanCatalogue.lean) imports the freshly
   built TauCeti classification **statement** and the freshly built
   DoroPilot statement. It restates four short definitions, so neither
   the CFSG proof library nor DoroIntegration is on the search path.
   [The comparison](scripts/compare-clean-catalogue.py) checks the value
   of this proposition against the exported theorem type. It then checks
   every record in the reference's dependency graph against the original
   proof export. The comparison resolves names, universes and expression
   references by structural SHA-256, ignoring local binder labels.
   It includes definition bodies, theorem proofs and recursor rules.
   All **57,991** records matched, with zero missing and zero changed.
   They include 44,541 theorem records, 12,522 definitions, 919 inductive
   blocks, three axioms, four quotient records and two opaque declarations.
   [Mutation tests](scripts/test-clean-catalogue.py) distinguish seven
   alterations and allow binder renaming.
4. [Lean's kernel replay of the clean module](source-checks-2026-12-11/catalogue/clean-kernel.tsv)
   checked its five definitions, then followed the proposition through
   59,338 kernel constants to exactly the usual three axioms. The export
   format groups several constants into a single inductive record. This
   accounts for the different count in the preceding comparison.

This links the meaning of the entire proposition to freshly compiled
sources. The original proof of that proposition still came from the
earlier build.

## Reducing the computation for the stock checker

The [stock run](source-checks-2026-12-11/catalogue/stock-literals.log)
took 22 minutes and exited with status zero. All 152,908 theorem
records were checked. The extra 182 declaration records are definitions
of list tails. The checker binary matches the [toolchain hash](source-checks-2026-12-11/toolchain.json).

Abbreviating long lists alone let the stock checker finish installation
but [exhausted the conversion budget](source-checks-2026-12-11/catalogue/factored-incomplete.log)
at `TitsText.allHR`. To make the computations smaller without changing
the theorem, [the second transformation](scripts/source-catalogue-steps.py)
names 182 closed list tails and splits exactly four certificate proofs
into 96, 54, 18 and 18 steps. Each step takes an arbitrary remaining list.
The proof passes the hypothesis about the next decoder state directly to
the preceding state. The kernel must verify the conversion on that prefix
and cannot evaluate the unknown tail. [All four isolated proofs passed](source-checks-2026-12-11/catalogue/four-proofs.log).
The [inverse comparison](scripts/test-catalogue-steps.py) recovered every
original record after expanding the aliases and restoring only those four
proof bodies.

The next [resource limit](source-checks-2026-12-11/catalogue/steps-incomplete.log)
was weak head reduction of `TitsText.eq`. [The final transformation](scripts/source-catalogue-literals.py)
expands four string literals to `String.ofList` of their character lists.
[An independent decoder](scripts/test-catalogue-literals.py) read all
821,340 character cells, reconstructed all four literals and reversed
the reordering of the lists. This recovered the preceding export byte
for byte. The two comparisons rejected 28 corruptions in total. The
catalogue theorem, its type and proof body, and the axiom set are unchanged.
The revised export has SHA-256
`78d2a90096e99746ae85d7f657c87d7bae604bf5d12659ee57bcd47ff0982dcf`.

Other attempts gave no verdict. Nanoda overflowed its stack, LeanChecker
exited on signal 9, and I stopped the redundant LeanChecker Paranoid run
when its reported footprint reached 143.7 GiB. None counts as a success.

## Reproduction

Run from `lean/DoroPilot/cfsg`. The small receipt check verifies archived
digests, phase counts and acceptance lines. It does not replay proofs.

```sh
python3 -B scripts/test-catalogue-evidence.py
```

For the existing local files, these commands check the proof input, the
checker patch, binary and logs, and reconstruct the combined evidence.
The last command also needs the intermediate experiments on this machine.

```sh
python3 -B scripts/source-high-fuel2.py --audit --out .lake/source/high-fuel2
python3 -B scripts/catalogue-evidence.py --out .lake/source/checked-receipts
```

For a new verification, use the pinned integration build, Python with
`orjson`, Git and Cargo. These commands assume fresh output directories.
With the original export already present, substitute `--audit-only` for
`--export-only`. The scripts pin the export format and the exact input.
A different export requires auditing the new file before applying any
index-based transformation.

```sh
python3 -B scripts/test-source-export.py
python3 -B scripts/source-export.py catalogue --export-only --rebuild-reference
python3 -B scripts/check-catalogue-inputs.py
python3 -B scripts/source-high-fuel2.py --out .lake/source/new-check
python3 -B scripts/source-high-fuel2.py --audit --out .lake/source/new-check
```

The clean comparison also requires the isolated mathlib, TauCeti and
standalone DoroPilot builds described in the [source report](SOURCE_REBUILD.md).

```sh
python3 -B scripts/test-clean-catalogue.py
python3 -B scripts/compare-clean-catalogue.py --kernel
```

For the separate stock check on a fresh copy of the original export, run

```sh
python3 -B scripts/source-catalogue-steps.py
python3 -B scripts/test-catalogue-steps.py
python3 -B scripts/source-catalogue-literals.py
python3 -B scripts/test-catalogue-literals.py
python3 -B scripts/source-export.py catalogue --output .lake/source/literals --audit-only --rebuild-reference
python3 -B scripts/check-catalogue.py --checker con-ron --jobs 9 \
  --input .lake/source/literals/catalogue/export.ndjson --out .lake/source/new-stock-check
```
