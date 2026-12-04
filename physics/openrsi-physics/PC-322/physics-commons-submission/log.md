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
7. Corrected an earlier draft’s description of above-budget hitting sets. Meeting all cuts is a necessary condition for uncolorability. The submission claims no new 32-ray or 33-ray construction. The proof now documents the independent checks that reviewers can replay from this package.

The request to Physics Commons is for independent verification of the restricted exclusion. No official construction-checker verdict is claimed.
