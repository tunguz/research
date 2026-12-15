# The commutant of a finite Moufang loop with trivial nucleus

Bojan Tunguz and J. D. Phillips

- [alphaXiv preprint](https://www.alphaxiv.org/abs/2612.finite-moufang-loop-commutant) · 15 December 2026
- [Rewritten manuscript (PDF)](finite-doro-rewrite.pdf), [LaTeX source](finite-doro-rewrite.tex) and [change log](REWRITE_CHANGES.md) · 14 December 2026
- [Original manuscript (PDF)](finite-doro.pdf) and [LaTeX source](finite-doro.tex) · 13 December 2026
- [Lean source and proof map](lean/README.md).
- [Lean 4.36.0 integration and reproduction instructions](lean/cfsg/README.md).
- [Final theorem](lean/cfsg/scripts/Full.lean) and [fresh-import statement check](lean/cfsg/scripts/CheckFull.lean).
- [Catalogue replay](lean/cfsg/CATALOGUE_REPLAY.md) and [upstream source-replay status](lean/cfsg/SOURCE_REBUILD.md).

The formal endpoint is `Doro.Imported.finiteDoro_of_full_cfsg : Doro.FiniteDoro`.
Its expanded type is:

    ∀ (L : Type) [Doro.MoufangLoop L] [Finite L],
      Doro.nucleus L = {1} → Doro.commutant L = {1}

The final theorem uses Lean 4.36.0. The standalone mathlib workspace at
`lean/` uses a different toolchain and exposes a parameterized endpoint; use
`lean/cfsg/` for the unconditional result. The checked axioms are `propext`,
`Classical.choice`, and `Quot.sound`.

## Reproduce

To build the preprint with TeX Live or MacTeX, run
`latexmk -pdf -interaction=nonstopmode -halt-on-error finite-doro-rewrite.tex`.
For the original manuscript, use `finite-doro.tex` instead.

For Lean, first follow
[the pinned setup](lean/cfsg/README.md#reproduce-the-checked-target) from
`lean/cfsg/`, then run `./scripts/verify-full.sh --stock` for the full entry
point and fresh-import check. The manifest pins the upstream libraries.
The copied generated Lean bridges are in `lean/cfsg/generated-snapshot/`;
setup regenerates those sources under `.lake/generated/`. The download
and build caches are not bundled. Setup requires network access, disk space,
and time; see the integration README for the supported cache path.

The original verification and independent catalogue-replay receipts are
under `lean/cfsg/`. The newer check logs in `verification/` use the existing
pinned build. An incremental check is not a complete cache-free replay of
the entire upstream classification. The local sources and proof entry
points were copied without changes; the paper was revised separately.

Run `shasum -a 256 -c SHA256SUMS` from this directory to check the snapshot.
