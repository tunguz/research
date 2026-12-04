# Verification record

## Starting materials

The supplied research kit contained Yohtaro Soga’s two-outsider result and an earlier pilot that settled the all-anchored three-outsider case. Gemini Neon supplied the proof, the main verifier and the certificates covering the remaining cases. Claude Fable performed the earlier independent audit. The steps below describe the Codex recheck of 4 December 2026.

## Recheck

1. Compared the theorem with the official PC-322 statement and reviewed the criticality and coloring arguments. Criticality forces a weak outsider to be perpendicular to both other outsiders and to its unique selected alphabet anchor. For three weak outsiders, a coloring extends precisely when at least one anchor is colored zero. The proof exhausts a superset of all realizable anchor triples.
2. Compared Soga’s seed with the pinned public revision. Its SHA-256 is `58db600eefbfc213c536412b8ba3fa2c289a5c431afc9df22bf931fbe69c8e70`. Replayed both original starter-kit checkers before packaging. Soga’s separate 34-ray construction belongs to his earlier submission.
3. Ran the combined exact verifier on the submission files. It excluded the two fully anchored host classes, found no weak-center exterior path, excluded all ten mixed host classes, and excluded all 596 all-weak anchor classes. The optional exact geometry census found 7,832 fixed-frame all-weak triads. [Full output](check_output.txt)
4. Ran the independent Python implementation on the submission files. It checked 128,292 transported colorings across all 276 concrete hosts with an anchored outsider and ruled out the required hitting set for each of the 12,596 possible all-weak anchor triples. [Full output](independent_output.txt)
5. Encoded each representative hitting-set problem with one clause per cut and a native bound on the number of selected rays. MiniCard independently returned UNSAT in all 609 instances. [Full output](minicard_output.txt)
6. Regenerated all eleven new certificate files in a fresh directory and compared them byte for byte. All matched. Checked the byte sizes and SHA-256 digests of all fourteen certificate files against the proof.
7. Corrected an earlier draft’s description of above-budget hitting sets. Meeting all cuts is a necessary condition for uncolorability. The initial submission claimed the exclusion through 30 rays. The independent checks are included in the package.

## Construction-checker follow-up on 4 December 2026

The first official run at commit `14e7b39c4526` reported L0 because the submitted directory lacked `rays.json`. Codex downloaded that same public commit and replayed both proof programs with CPython 3.13.11. The main check finished with zero unresolved cases in 3.37 seconds. The independent audit finished in 51.9 seconds. [Commons verdict](https://github.com/OpenRSI-Foundation/physics-commons/issues/203#issuecomment-7419862971)

For the revised submission, Codex took the budget-30 alphabet selection from mixed host 01 in §3.3 of the proof, added its three exterior rays, and tested the resulting coordinates. A MiniCard search selected alphabet rays meeting every certified cut. Glucose3 found the full coloring clauses unsatisfiable and a satisfying assignment for each of the 33 single-ray deletions. The accompanying standard-library verifier independently checks these properties directly from the coordinates and verifies three unavoidable outsiders via normalized overlaps. The requested official recheck concerns this construction. The exclusion through 30 rays has a separate request for a maintainer audit. [Companion construction and replay](README.md#33-ray-companion-for-the-official-construction-checker)
