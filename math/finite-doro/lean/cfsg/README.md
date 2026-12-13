# Connecting finite Doro to CFSG

This second Lake workspace builds the sources in [DoroPilot](../README.md)
with the toolchain of AxiomMath's proof. It has its own manifest and build
directory. The main project remains usable with just mathlib.

## Verified finite Doro theorem

On 11 December 2026, Lean 4.36.0 checked the following theorem in
[Full.lean](scripts/Full.lean) with **no remaining hypotheses**.

```lean
Doro.Imported.finiteDoro_of_full_cfsg : Doro.FiniteDoro
```

A [fresh import](scripts/CheckFull.lean) also checked the explicit statement

```lean
∀ (L : Type) [Doro.MoufangLoop L] [Finite L],
  Doro.nucleus L = {1} → Doro.commutant L = {1}
```

The axiom list is exactly `propext`, `Classical.choice`, `Quot.sound`.
The upstream results and the four unparameterized conclusions all passed
the same check. The verification uses the pinned libraries and their
compiled dependencies. See [end-to-end verification](#end-to-end-verification)
for the commands and scope. The [verification output](verification-2026-12-11.txt)
includes the input hashes and the axiom reports.

The [independent catalogue replay](CATALOGUE_REPLAY.md) passed on the
original exported proof after raising three checker resource limits.
The unmodified checker also accepted a version with four certificate
computations split into smaller steps. The result still takes the classification statement and sporadic bound
as arguments. The [source rebuild](SOURCE_REBUILD.md) is checking their
proofs. Its [coverage report](source-checks-2026-12-11/progress/progress.json)
separates completed builds from kernel replays and omits checks of exports
from the earlier build.

## What the default target proves

[ZStar](DoroIntegration/ZStar.lean) and [OddOrder](DoroIntegration/OddOrder.lean)
apply the imported proofs
[CFSG.ZStar.glauberman_zStar](https://github.com/AxiomMath/CFSG/blob/b74053fde8c09f763d5537cedc5270ef8a8676b0/CFSG/LocalAnalysis/ZStar.lean)
and [CFSG.FeitThompson.isSolvable_of_odd_natCard](https://github.com/AxiomMath/CFSG/blob/b74053fde8c09f763d5537cedc5270ef8a8676b0/CFSG/FeitThompson/OddOrderTheorem.lean).
Consequently [fusion and moved_involution](DoroIntegration/Fusion.lean)
have no classification, automorphism-table, Z* or even-order premises.
In particular the rotation of a moving triality on a finite nonabelian
simple group moves an involution to a different conjugacy class.

[Recognition](DoroIntegration/Recognition.lean) specializes the previous
five-premise result to three premises for an arbitrary family of carriers.
[The catalogue endpoint](DoroIntegration.lean) goes further by using
[TauCeti's actual index and groups](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/GroupTheory/SpecificGroups/CFSG/Classification.lean).
[The exhaustive case split](DoroIntegration/Catalogue.lean) proves
`lie_entry (i : TauCeti.ValidLieTypeIndex) : Entry i.Group` for all 17
constructors, without an external Lie-family hypothesis. The
[split D₄ calculation](DoroIntegration/D4Structure.lean) also proves
`SplitD4Lang`, `SplitD4Structure` and `D4AutomorphismTables` without
external hypotheses. The catalogue theorem takes two arguments.

| Argument | Content |
| --- | --- |
| `TauCeti.ClassificationStatement.{0}` | Every finite simple group is isomorphic to a listed group. Only the forward implication is used. |
| `SporadicBound` | The upstream proposition `CFSG.HardMathSupport.Timmesfeld.Coordinator.SporadicOuterLeTwo`, bounding the order of the outer group by two on sporadic entries. |

These same arguments yield `Doro.Imported.liebeck_of_catalogue`,
`hall_of_catalogue`, `q0_of_catalogue` and `finiteDoro_of_catalogue`.
[Full.lean](scripts/Full.lean) supplies both arguments and derives the
corresponding results without any catalogue or recognition hypothesis.

### Family calculations

[Entry](DoroIntegration/Screen.lean) accepts the original ordinary
automorphism data or the following weaker test. If the automorphisms
satisfy `r*r*r = 1` and `⁅s,r⁆ = r`, then `r` preserves every involution
class. These two relations make sense without a triality norm or a loop.
It suffices that `r*r` preserves these classes since `r⁴ = r`.
The CFSG property `OutPNice 3` also suffices. AxiomMath's first few
subgroup conditions force such an `r` to be inner.
The [transport proof](DoroIntegration.lean) transfers the action only to
the entry supplied by classification. Finiteness and simplicity there
follow from the isomorphism, with no additional catalogue axioms.

| Entries | Checked argument |
| --- | --- |
| Cyclic and alternating | [Commutativity](DoroIntegration/FamilyEntry.lean) excludes the former. [The outer order bound](DoroIntegration/Alternating.lean) includes the exceptional degree six. |
| Untwisted A | [One involution class for PSL₂](DoroIntegration/PSLTwo.lean) in every characteristic. In higher rank the [automorphism commutator](DoroIntegration/Linear.lean) acts by a linear conjugator. Its square has square determinant, which [an element of the centralizer](DoroIntegration/LinearDet.lean) can cancel. |
| B and C | [Symplectic automorphisms](DoroIntegration/Symplectic.lean), [even B](DoroIntegration/EvenSymplectic.lean), [rank two](DoroIntegration/SymplecticTwo.lean) and [inner commutators for odd B](DoroIntegration/OddOrthogonal.lean). |
| Suzuki | [Conjugacy of involutions](DoroIntegration/Suzuki.lean) on the TauCeti carrier. |
| Twisted A | A [Hermitian invariant line or plane](DoroIntegration/UnitaryDet.lean) gives a [centralizer determinant correction](DoroIntegration/UnitaryMatrix.lean). [Squaring](DoroIntegration/UnitarySquares.lean) works in every characteristic, even with diagonal index divisible by three. |
| D of rank ≥ 5 and twisted D | [A fourth power of a commutator is inner](DoroIntegration/SplitOrthogonal.lean) by two successive squarings, first to isometries and then to their derived group. This covers [the minus model](DoroIntegration/TwistedOrthogonal.lean) down to rank four. |
| Split D₄ | [The actual catalogue group](DoroIntegration/SplitModel.lean) is isomorphic to Doro's projective group over the fixed field. [The derived subgroup](../DoroPilot/D4StatedDerived.lean) and [the scalar quotient](../DoroPilot/D4StatedMatrix.lean) match in every characteristic. The [outer projections, torus and graph–field calculation](#split-d₄-automorphisms) complete the identification of the action. |
| E₇, E₈ | [The outer map](DoroIntegration/ExceptionalBase.lean) has abelian target and kernel of order dividing two and one respectively. [The rotation](DoroIntegration/OuterCriterion.lean) lands in that kernel and has cube one, so it is inner. |
| G₂, F₄ | [The normal forms](DoroIntegration/ExceptionalEFG.lean) give a map on automorphisms with inner kernel and abelian target. For G₂ in characteristic three and F₄ in characteristic two the exceptional automorphism squares to Frobenius. |
| E₆, ²E₆ | [Both groups](DoroIntegration/E6.lean) admit diagonal actions of possible order three in the outer group. [Preservation of involution classes](DoroIntegration/E6Fusion.lean) suffices, including when three divides the diagonal order. |
| ³D₄ | [The field projection over the cubic extension](DoroIntegration/TrialityD4.lean) has inner kernel in both characteristic cases. This is the twisted group. |
| ²G₂, ²F₄ | The [small Ree](DoroIntegration/ReeSmall.lean) and [large Ree](DoroIntegration/ReeLarge.lean) fixed groups have cyclic outer group. The [comparison by normality](DoroIntegration/ReeDescent.lean) identifies the derived central quotient for the large Ree case. |
| Tits | [Comparison with the action on 1,755 points](DoroIntegration/TitsPermutation.lean) and [the two representatives](DoroIntegration/TitsClasses.lean) bound the number of involution classes by two. [An automorphism with cube one](DoroIntegration/TwoClasses.lean) fixes both classes. |

### Why the E₆ cases work

An automorphism commutator has trivial image in the abelian field and
diagram factors. Its diagonal component can still act nontrivially on
the group. To rule out triality it suffices to conjugate each involution
to its diagonal image inside the finite simple group.

* In odd characteristic, conjugate an involution to a torus in the
  rational adjoint group. The diagonal centralizes the representative.
  Its commutator with the conjugator belongs to the finite simple group
  and gives the desired conjugacy. The [split](DoroIntegration/E6Odd.lean)
  and [twisted](DoroIntegration/E6TwistedOdd.lean) arguments treat the
  rationality step separately.
* In characteristic two, reduce to a product on pairwise orthogonal
  roots. A diagonal rescales the nonzero parameters. For
  [split E₆](DoroIntegration/E6Even.lean) the finite torus can normalize
  both products to the same one. In [²E₆](DoroIntegration/E6TwistedEven.lean)
  the parameters and the torus elements must also respect diagram Frobenius.

### Split D₄ automorphisms

The proof covers every finite field for which the specified projective
group is simple. It uses the projective group on four hyperbolic planes
and the adjoint Chevalley model over the **same** field.

1. **Pinning.** The [vector block](DoroIntegration/D4PinBlock.lean) of
   the minuscule representation has coordinates
   `(v₃, −v₆, v₅, v₄ | −v₇, v₂, −v₁, −v₀)`.
   [Descent through the kernel](DoroIntegration/D4PinQuotient.lean) and
   [one diagram adjustment](DoroIntegration/D4Pin.lean) give an isomorphism
   sending all four positive and four negative simple root maps to the
   Chevalley maps with unchanged parameters. The central node is 2. The
   three arms are 3, 0, 1 in the project's rotation order.
2. **Normal form.** [Opposite Sylow subgroups](DoroIntegration/D4Normal.lean)
   give a representative permuting the simple root pairs. Their commutations
   determine the D₄ diagram. Removing the [arm permutation](DoroIntegration/D4Arms.lean)
   leaves [one common field automorphism and reciprocal scalings](DoroIntegration/D4Shape.lean).
   This argument applies to arbitrary automorphisms.
3. **Uniqueness modulo inner automorphisms.** If an inner representative
   has diagram part `p`, multiply it by its conjugate under rotation `r`.
   The product is inner with diagram `p r p r⁻¹`. In S₃ this is a rotation
   power, nonidentity whenever `p` is nonidentity. For a rotation power,
   the representative preserves the opposite unipotent groups and an
   inner representative acts through the torus. Thus `p = 1`, and evaluation
   at parameter one then at arbitrary parameters forces the field part
   to be trivial. [Rigidity](DoroIntegration/D4Rigidity.lean) gives
   [the two quotient maps](DoroIntegration/D4Projection.lean) and verifies
   their values on the diagram and [field sections](DoroIntegration/D4FieldSection.lean).
4. **Joint kernel.** Its classes have representatives acting by reciprocal
   scalars. Explicit [coroot words](DoroIntegration/D4DiagonalCoroot.lean)
   lift their squares and their norms under rotation to inner automorphisms.
   Hence the [diagonal group](DoroIntegration/D4DiagonalKernel.lean) has
   exponent dividing two and no nontrivial rotation-fixed element.
   [The torus lifts and inner-diagonal preimage](DoroIntegration/D4Outer.lean)
   refer to this same quotient.
5. **Graph–field involutions.** A [nonidentity field involution](DoroIntegration/D4LangField.lean)
   forces `q = p^(2k)` with `k ≥ 1`. On the algebraic closure, compose
   the [arm transposition](DoroIntegration/D4LangReflection.lean) with
   the `p^k` Frobenius. The [square](DoroIntegration/D4LangTwist.lean)
   is the `q` Frobenius. Its [fixed points](DoroIntegration/D4LangPoints.lean)
   induce precisely the inner-diagonal group. This action is faithful by
   [degree-two interpolation](DoroIntegration/D4LangCentral.lean), since
   `q ≥ 4`. [Twisted Lang descent](DoroIntegration/D4Lang.lean) gives a
   conjugator in that group. The [diagonal correction](../DoroPilot/D4Adjoint.lean)
   already in the standalone proof gives the required inner conjugator.

### Source adaptations

[prepare-bridges.py](scripts/prepare-bridges.py) and
[prepare-e6.py](scripts/prepare-e6.py) generate Lean source in
`.lake/generated/DoroBridge` from the pinned AxiomMath tree. They isolate
the even-characteristic comparison proofs, the F₄ normal form and the
²E₆ root reduction from unrelated imports. In particular the F₄ proof
uses the general Sylow opposition and simple-root permutation results,
and the field-power lemma follows from cyclicity of finite-field
automorphisms. The generated declarations live in separate namespaces.
Lake compiles the proofs, and the replay checks them again. The local
Tits and D₄ adaptations identify their sources in the headers.
The upstream adaptations are distributed under [Apache 2.0](LICENSE-AxiomMath).

## Reproduce the checked target

Run from this directory. [The manifest](lake-manifest.json) pins Lean
4.36.0's mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`,
TauCeti at `d91980bdc255e6e50506be147ad9bcb88eb9fcc0` and AxiomMath
at `b74053fde8c09f763d5537cedc5270ef8a8676b0`. The sparse checkout
avoids unrelated certificate files with names differing only in case.
Run the fetch script before the first Lake command. It also prepares
the generated Lean modules when a matching checkout is already present.
For an older sparse checkout of the same revision, first extend the
selection with `git -C .lake/packages/cfsg sparse-checkout add --stdin < scripts/sparse-patterns`.
No upstream proof files need editing.

```sh
./scripts/fetch-cfsg.sh
lake exe cache get
export LAKE_CONFIG="$PWD/tauceti-cache.toml" LAKE_CACHE_DIR="$PWD/.lake/cache"
lake cache get --service tauceti-public --package=TauCeti \
  --repo=TauCetiProject/TauCeti --rev=d91980bdc255e6e50506be147ad9bcb88eb9fcc0 \
  --mappings-only
LEAN_NUM_THREADS=6 lake build
python3 -B scripts/audit.py --replay
```

The TauCeti cache steps are optional. They retrieve upstream artifacts.
The build compiles the imported AxiomMath proof sources. The audit
uses [a fresh import](scripts/Check.lean) to test signatures and checks
the transitive axiom sets against `propext`, `Classical.choice` and
`Quot.sound`. Omit `--replay` to skip the additional Lean kernel replay
of the three local libraries. [The replay script](scripts/replay.py) calls
the bundled LeanChecker function [replayFromImports](scripts/Replay.lean)
in one process per module. This avoids a crash observed in Lean 4.36's
batch checker in `Lean.findOLean`. The replay covers DoroPilot, DoroBridge and
DoroIntegration. Imported dependencies are outside this replay.
Increase `REPLAY_JOBS` from the default of 3 if resources permit.

### Checks on 11 December 2026

The default Lake build passed. All 114 axiom checks passed, including
`splitD4Lang`, `splitD4Structure`, `splitD4Tables` and the final implications.
On Lean 4.36.0 independent replay covered all 120 DoroPilot modules,
21 generated DoroBridge modules and 70 DoroIntegration modules.
A fresh sparse fetch reproduced every source and data file present in
the working AxiomMath checkout and regenerated all 21 adapted modules
byte for byte. Extending the previous sparse selection was tested as well.
The standalone Lean sources were unchanged in this round.

## End-to-end verification

After the preparation steps above, run from this directory with the same
environment variables. The default [verification script](scripts/verify-full.sh)
builds the local libraries, checks the 114 signatures and axiom sets, prepares
the upstream imports, and runs both proof checks below.

```sh
./scripts/verify-full.sh
```

To include a separate stock compiler build and the fresh import test, run
`./scripts/verify-full.sh --stock`. The default workflow and the stock
compiler route have both been tested. The main Lake target stays small
enough to work without the full cache.

### What was checked

1. **Recheck compiled proof terms.** [CheckCached.lean](scripts/CheckCached.lean)
   loads the ordinary local build and the two upstream theorem bodies from
   their private Lean artifacts. It checks the modules of origin and the order
   of dependencies, then asks the kernel to check each term under a fresh
   name. It applies `finiteDoro_of_catalogue` to these two newly checked proofs
   and checks the result against `Doro.FiniteDoro`. The run loaded 68,797
   modules. The two proof terms and the final application all passed.
2. **Rebuild the two upstream sources.** [rebuild-roots.py](scripts/rebuild-roots.py)
   gets both files directly from the pinned Git tree and checks their SHA-256
   digests. Stock Lean compiles the unchanged
   [sporadic proof](https://github.com/AxiomMath/CFSG/blob/b74053fde8c09f763d5537cedc5270ef8a8676b0/CFSG/HardMathSupport/Timmesfeld/Proving/SporadicOuterLeTwo.lean)
   first, then the unchanged
   [classification proof](https://github.com/AxiomMath/CFSG/blob/b74053fde8c09f763d5537cedc5270ef8a8676b0/CFSG/Statement.lean)
   with the rebuilt sporadic module available.
   [ElabFull.lean](scripts/ElabFull.lean) checks the paths to both new objects.
   It loads the existing nonmodular Doro library and the public CFSG interfaces
   in two stages, then calls Lean's frontend on all commands of the original
   [Full.lean](scripts/Full.lean). The run loaded 73,671 modules. It verifies the
   four types and checks the transitive axiom sets of all six theorems.
3. **Build an importable module with stock Lean.** [modular.py](scripts/modular.py)
   makes scratch copies of the 188 local modules reachable from the final
   proof. Lean's module system requires modular imports all the way down.
   The copies change visibility, expose some private helpers and add
   `import all` for the TauCeti definitions that need to unfold. The script
   checks that the declaration bodies are preserved. Stock Lean compiles
   these modules and `Full` using the two source rebuilds. A separate Lean
   process imports `Full` and checks the expanded loop statement. The
   original library files and the sparse CFSG working tree are unchanged.

| Checked theorem | Type or purpose |
| --- | --- |
| `CFSG.classification_finite_simple_groups` | Catalogue coverage |
| `CFSG.HardMathSupport.Timmesfeld.Proving.sporadicOuterLeTwo_holds` | Outer automorphism bound for sporadic entries |
| `Doro.Imported.liebeck_of_full_cfsg` | `Doro.LiebeckRecognition` |
| `Doro.Imported.hall_of_full_cfsg` | `Doro.HallLiebeckRecognition` |
| `Doro.Imported.q0_of_full_cfsg` | `Doro.Q0` (Theorem 3.4) |
| `Doro.Imported.finiteDoro_of_full_cfsg` | `Doro.FiniteDoro` (Theorem 1.1) |

For a quick repeat after setup, the kernel check and source check can be
run separately. The third command requires the stock compiler build.

```sh
lake env lean --run scripts/CheckCached.lean
lake env lean --run scripts/ElabFull.lean
LEAN_PATH="$PWD/.lake/modular:$(lake env printenv LEAN_PATH)" lean scripts/CheckFull.lean
```

### Cache and verification boundary

[restore-upstream.py](scripts/restore-upstream.py) uses the
[public AxiomMath manifest](https://cfsg-downloads.axiommath.workers.dev/lake/revisions/AxiomMath/CFSG/pt/x86_64-unknown-linux-gnu/tc/leanprover--lean4---v4.36.0/b78a4e29973b8eaa19bd9f951f597338d80ff356.modules.jsonl)
for Lean 4.36.0 at `b78a4e29973b8eaa19bd9f951f597338d80ff356`.
This is the parent of the [pinned revision](https://github.com/AxiomMath/CFSG/commit/b74053fde8c09f763d5537cedc5270ef8a8676b0).
A Git tree comparison found only `README.md` changed. The restore checks
the manifest's SHA-256 and the [Lake content hashes](scripts/CacheHash.c)
of the archives before unpacking with Lean's `leantar`. The Linux cache
was usable on this Apple silicon Mac. Only Lean object and interpreter
data are retained, with no Linux native libraries loaded.

The [index](scripts/upstream-index.txt) selects 54,317 data modules and
6,612 more modules needed for interpreter imports. It uses zero-based,
half-open ranges in that particular manifest. [index-upstream.py](scripts/index-upstream.py)
can regenerate it and [the list of TauCeti imports](scripts/upstream-tau.txt)
given a complete CFSG source tree at the pin. The 60,929 selected archives
total about 9.1 GB compressed. Allow about 35 GB extra for the restore
and temporary files beyond the default build. The ignored directories
`.lake/verification` and `.lake/modular` isolate this work. A repeated
restore reuses existing files. Use `python3 -B scripts/restore-upstream.py --refresh`
to check the archives again and replace the extracted objects.

**Trust boundary.** The theorem has no extra mathematical premise or
nonstandard axiom in the Lean checks. These are incremental Lean builds.
They trust imported dependencies and Lean's exported axiom information.
The independent local replay above covers the three local libraries.
The [source verification project](SOURCE_REBUILD.md#run-or-resume) tracks
the additional work needed to recompile and replay all upstream imports.
From this directory, `python3 -B scripts/source-run.py --status` reads
the live build and replay counts.
