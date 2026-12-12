# Track Z: The order-6 cyclic phase-copy family Z6c

Generated from the workflow output: the track agent's own report, followed by each claim with the verdicts of its skeptics, then the final critic's notes on this track. Where a skeptic marked a claim overstated or refuted, its corrected statement is quoted; the corrected statements, not the original claims, are the ones used in [../README.md](../README.md). Paths are relative to `pc1816-unrestricted-5x8/`. `$PY` is the Python virtualenv used for the run (see [../README.md](../README.md#reproducing)); `python3` is the system Python 3.9 (standard library only).

Track status: **completed**

## Report

Nothing at or below T(m) was found anywhere in the Z6c family. The target is settled for every state, not just at I.

Family and classes (numerical bookkeeping). The 400 Z6c configurations in cfg_eis.json (300 of order 6, 100 of order 3; the queue files hold identical copies) were rebuilt from the 25 Eisenstein seeds and matched to the stored floats. Up to monomial unitaries and complex conjugation they form 163 classes. Testing arbitrary unitaries and antiunitaries merges none of them.
- 69 classes (160 configurations) are equivalent to configurations that round one evaluated:
  - F's nine order-6 copies are the seven-basis Fourier configuration, mubF6_s6:000|001|002|003|004|005;
  - the three-basis copies that the census called new are mubF6_s2:000|003;
  - the order-3 copies are the Z3c configurations;
  - the degenerate order-6 copies of the seeds with zero entries are the S4/S5/C4/Z3c configurations (one is also gauss13_13:Z4c).
- 94 classes (240 configurations) are new, and all have seven distinct bases, so T = 6.

Method. For words, the cone test is a direct-Clarabel SOCP; it agreed with round one's CVXPY cone on 450 test cases. The bounds come from pairwise-incompatible words. Two words are compatible at G if one Bob setting can exclude both, i.e. G lies in the cone spanned by the lines perp(a,b) (a in w1, b in w2) and the planes of rays common to both words. If r words are pairwise incompatible, every Bob setting excludes at most one of them, so at least r settings are needed. This is also a lower bound on the fractional cover.
- Each pair gets one Hermitian separator over Q(omega): nonnegative on those lines and planes, with tr(HG) < 0.
- For a statement valid at every state, the separator H is combined with single-word dual matrices H_j so that -(H + sum H_j) is positive definite. This makes the incompatibility hold on all of W.
- verify_certs.py is a standalone checker using only the Python standard library. It rebuilds every configuration exactly in Z[omega] from the seed and checks all 330 certificate files: all pass.

1. At G = I and for W.
- 147 classes have a word that cannot be excluded at I; each has an exact Farkas certificate.
- 134 classes have empty W, with exact certificates: no perfect game at any state with any number of Bob settings. These are 67 new classes plus every one of the 67 old ones (classes 110 and 153 needed a recheck with a larger entry bound).
- This makes round one's numerical W-emptiness exact for all the Z3c/S4/C4 equivalents and for mubF6_s2:000|003.
- 29 classes have W nonempty (numerical): 16 alive at I (14 new, plus the Fourier and 4-MUB classes) and 13 dead at I whose W misses I/3 (max lambda_min 0.30–0.33). For all but the 4-MUB class, W is larger than {I/3}: its Gell-Mann support is 0.01–0.23.

2. Target eis21_24:Z6c_13_o6 (6 equivalent configurations).
- At I/3: at least 10 Bob settings (10 words, 45 exact separators).
- At 34 exact rational marginals spread over W (eigenvalues 0.278–0.361): at least 10.
- At every state: at least 8 (8 words pairwise incompatible on all of W, 28 certificates).
- So no 7x6 game exists with these Alice measurements for any state.
- Three more new classes are settled for every state the same way: eis21_23:Z6c_13 needs at least 9, and eis21_23:Z6c_25 and eis19_16:Z6c_15 need at least 8.

3. The other new classes alive at I (exact at I/3).
- 12 of them need at least 12 settings (the search stops at 12), and eis21_23:Z6c_12 needs at least 9.
- The 4-MUB class needs at least 12 at I, which makes round one's numerical 12 exact. Its W = {I/3} is still numerical.

4. Sample points. Every class with nonempty W needs at least 8 settings (the search stops at 8) at 29–35 exact points of W each, 1,008 exact points in total. The one exception is the Fourier class at I/3.

5. Fourier class (round one's lead #1).
- It needs at least 8 settings at 48 exact points away from I/3, including points within eigenvalue distance about 0.004 of I/3 in seven directions.
- At I/3 itself only 5 pairwise-incompatible words were found, so the exact bound there is 5. Round one's fractional cover of 7 there is numerical.
- So 7x6 is excluded at every non-maximal state sampled, but not for every state.

## Claims and verdicts

### Z1 [exact] — verdict: survives-but-overstated

Target eis21_24:Z6c_13_o6 (class 161, 6 member configurations) needs at least 8 Bob settings at every shared state, so it has no 7x6 game. It needs at least 10 at G = I/3, and at least 10 at 34 exact rational marginals spread over W (W is larger than {I/3}; eigenvalues 0.278–0.361).

*Evidence:* certs/pairsW_target.json: 8 words; 28 pair separators H over Q(omega), each with 4–17 single-word dual matrices H_j and -(H + sum H_j) positive definite. certs/pairsI_target.json: 10 words with 45 separators, tr H < 0. certs/pointsG_target.json: 34 exact points of W, each with a certified 10-word set (tr(H G) < 0). Numerically 10 at all 35 sampled points.

*How to check:* cd round2/phasecopy && python3 -B verify_certs.py certs/pairsW_target.json certs/pairsI_target.json certs/pointsG_target.json

- **Skeptic (logic lens): overstated**, confidence high.
  Corrected statement: Target eis21_24:Z6c_13_o6 needs at least 8 Bob settings at every shared state, so no 7x6 game exists with these Alice measurements. Its class 161 has 6 member configurations, all exactly monomially equivalent to it, so the bound holds for all six. Evidence: 8 words that are pairwise incompatible on all of W, with 28 exact certificates. The target needs at least 10 settings at G = I/3 (exact). It also needs at least 10 at 29 distinct exact rational marginals: I/3 plus 28 others. The file's 34 certified entries include 5 duplicates. The eigenvalues of these points span 0.280 to 0.363. That these points lie in W, and so that W is larger than {I/3}, is only a numerical result.
- **Skeptic (independent lens): overstated**, confidence high.
  Corrected statement: Target eis21_24:Z6c_13_o6 (class 161; all 6 members are exactly monomially equivalent to it) needs at least 8 Bob settings at every shared state, so it has no 7x6 game (exact). It needs at least 10 at G = I/3 (exact). It also needs at least 10 at the 34 certified point entries, but these are only 29 distinct exact Q(omega) marginals: I/3 plus 28 non-maximal points. Five entries are exact duplicates, and I/3 is listed twice, as 'lmin' and as 'I/3'. Every one of these points lies in W (exact, by this check; I/3 and 11 of the others lie on the boundary of W), so W is larger than {I/3}. The eigenvalues of the certified points span 0.2799–0.3630, not 0.278–0.361.

### Z2 [exact] — verdict: survives

Three more new classes need more than 6 Bob settings at every state: eis21_23:Z6c_13_o6 (class 152, 2 configurations) needs at least 9; eis21_23:Z6c_25_o6 (class 157, 2 configurations) and eis19_16:Z6c_15_o6 (class 98, 1 configuration) need at least 8.

*Evidence:* pairW certificates: words pairwise incompatible on all of W, found as cliques of the W-uniform incompatibility graph on the words that recur most often in the sample-point sets (wgraph.py), each pair certified exactly.

*How to check:* cd round2/phasecopy && python3 -B verify_certs.py certs/pairsW_c152.json certs/pairsW_c157.json certs/pairsW_c098.json

- **Skeptic (logic lens): confirmed**, confidence high.
- **Skeptic (independent lens): confirmed**, confidence high.

### Z3 [exact] — verdict: survives

134 of the 163 classes have empty W, so no perfect game exists for any state or any number of Bob settings: 67 of the 94 new classes and all 67 old W-empty classes. Every one of the 147 classes with a word that cannot be excluded at G = I has an exact certificate for such a word.

*Evidence:* certs/wempty_cNNN.json: words w_j and H_j over Q(omega), each H_j PSD on every plane a^perp of its word, with -(sum H_j) positive definite. certs/dead_cNNN.json: one word and an H that is PSD on its planes with tr H < 0. Configurations are rebuilt exactly from the seed columns in Z[omega].

*How to check:* cd round2/phasecopy && python3 -B verify_certs.py certs/wempty_c*.json | tail -1 && python3 -B verify_certs.py certs/dead_c*.json | tail -1   # expect 134 of 134 and 147 of 147

- **Skeptic (logic lens): confirmed**, confidence high.
- **Skeptic (independent lens): confirmed**, confidence high.

### Z4 [exact] — verdict: survives

Every new class with all words excludable at G = I needs more than 6 Bob settings there: at least 12 for 12 classes (the search stops at 12), at least 10 for the target, and at least 9 for eis21_23:Z6c_12_o6. The 4-MUB class (eis3_0:Z6c_02_o3 = mubF6_s3:000|002|004) needs at least 12 at I/3, which excludes 4x11 there exactly. Its W = {I/3} is only numerical.

*Evidence:* certs/pairsI_*.json (15 files): pairwise-incompatible word sets at I/3, with a Q(omega) separator for every pair (tr H < 0; nonnegative on the lines perp(a,b) and the planes of common rays).

*How to check:* cd round2/phasecopy && python3 -B verify_certs.py certs/pairsI_*.json

- **Skeptic (logic lens): confirmed**, confidence high.
- **Skeptic (independent lens): confirmed**, confidence high.

### Z5 [exact] — verdict: survives-but-overstated

Every class with nonempty W needs at least 8 Bob settings at each of 29–35 exact points of its W (1,008 points in total), except the Fourier class (eis3_0:Z6c_01_o6, round one's lead #1) at I/3. That class needs at least 8 at 48 exact points away from I/3, including points within eigenvalue distance about 0.004 of I/3. At I/3 itself only 5 pairwise-incompatible words were found, so the exact bound there is 5; round one's 7 there is numerical.

*Evidence:* certs/pointsG_*.json (30 files): rational marginals G of trace 1, exactly positive semidefinite, each with a certified set of pairwise-incompatible words (tr(H G) < 0). The points are the W support optimizers pulled 3% inward, the max-lambda_min point, the centroid and 16 midpoints; certs/pointsG_c000_probe.json adds points on segments from I/3. This is exact only at these points: it says nothing about the rest of W.

*How to check:* cd round2/phasecopy && python3 -B verify_certs.py certs/pointsG_*.json

- **Skeptic (logic lens): overstated**, confidence high.
  Corrected statement: Exact (at the listed matrices only): each of the 29 classes with numerically nonempty W needs at least 8 Bob settings at every certified sample point. The only exception is the Fourier class (eis3_0:Z6c_01_o6) at exactly I/3. The 1,008 figure counts certified point records, not points. There are 873 distinct exact matrices, and 70 of the records are copies of I/3. Per class there are 1 to 34 distinct points, not 29 to 35:
  - the 4-MUB class eis3_0:Z6c_02 has only I/3, repeated 35 times;
  - eis13_9:Z6c_15 has 4 distinct points;
  - eis13_9:Z6c_13 has 8;
  - eis12_6:Z6c_25 and eis21_23:Z6c_25 have 27 each.

  That the points lie in W is only numerical. 23 distinct certified points (25 records) in 9 classes are proven exactly to lie outside W, so the bound there is vacuous. Those classes are eis9_5:Z6c_13, eis12_6:Z6c_12, eis12_6:Z6c_25, eis19_16:Z6c_14, eis19_16:Z6c_15, eis19_18:Z6c_21, eis21_23:Z6c_13, eis21_23:Z6c_15 and eis21_23:Z6c_25.

  The Fourier class has 46 distinct certified points away from I/3, not 48, all with bound 8 and all numerically in W. They include 7 points at operator-norm distance 0.0029 to 0.0055 from I/3, in seven directions. Its 7 records with a bound below 8 are all exactly I/3. At I/3 the track's own file holds an exactly verified set of 6 pairwise-incompatible words (label mid(lmin,dir7+)), so the exact pairwise bound there is 6, not 5. Round one's 7 at I/3 remains numerical, so 7x6 is still not excluded at I/3.
- **Skeptic (independent lens): overstated**, confidence high.
  Corrected statement: Exact (re-verified with independent code): all 1,008 labelled certified points in the 30 pointsG files carry valid sets of pairwise-incompatible words. Each G is rational, has trace 1 and is PSD, and each pair has a Hermitian separator over Q(omega) with tr(HG) < 0. This gives at least 8 Bob settings at that G for every class with nonempty W (at least 10 for the target), except the Fourier class at I/3.

  The 1,008 labels are only 873 distinct marginals:
  - the 4-MUB class c001 lists the single point I/3 35 times;
  - c051 has 4 distinct points, c049 has 8 and c157 has 27;
  - most classes alive at I list I/3 twice.

  47 of the distinct points are exactly outside W: some single word provably cannot be excluded there, so the bound is vacuous. They fall in 14 classes: 14 in c157, 5 in c036, 3 each in c049, c051, c100, c113 and c152, and 1 or 2 in seven others. Of the remaining points, 718 are numerically inside W and 109 sit on its numerical boundary (membership undetermined). Classes c001, c049, c051 and c157 have no certified point numerically inside W.

  Fourier class (eis3_0:Z6c_01_o6):
  - At least 8 settings at 46 distinct exact points away from I/3, not 48. The labels dir7+ and mid(lmin,dir7+) are exactly I/3, with bounds 5 and 6.
  - None of the 46 is outside W: 39 are numerically inside and 7 on the boundary with nonnegative margin.
  - They include points 0.0029 to 0.0055 in eigenvalue from I/3 in seven directions; several near 0.004 are numerically inside W.
  - At I/3, the track's own pointsG_c000.json (point mid(lmin,dir7+), G = I/3 exactly) certifies 6 pairwise-incompatible words. So the exact bound at I/3 is 6, not 5. That is still below 7, so 7x6 at I/3 remains open.
  - Round one's 7 at I/3 is numerical (cg_sym LP, labelled numerical in C3), as stated.

### Z6 [numerical] — verdict: survives

The 400 Z6c configurations form 163 classes up to monomial unitaries and complex conjugation; arbitrary unitaries and antiunitaries merge no further. 69 classes (160 configurations) are equivalent to configurations round one evaluated: F's nine order-6 copies are mubF6_s6:000|001|002|003|004|005; the census's three 'new' three-basis copies are mubF6_s2:000|003; the rest are Z3c/S4/S5/C4 configurations. 94 classes (240 configurations) are new, all with m = 7.

*Evidence:* data/z6c_classes.json records, for each class, its members, explicit monomial maps (permutation, conjugation, phases) and the equivalent round-one configurations with their result files. All configurations were rebuilt from seed and generator and matched to cfg_eis.json; ray matching uses floating point with tolerance 1e-7.

*How to check:* cd round2/phasecopy && $PY -B dedup.py   # prints the class counts; compare with data/z6c_classes.json

- **Skeptic (independent lens): confirmed**, confidence high.
- **Skeptic (stress lens): confirmed**, confidence high.

## Critic's notes

- **high** (F3, Z): Any-state coverage of the Fourier phase-copy and Z6c families rests on point samples only.
  - F3: 23 larger-W orbits besides Cabello's (2 five-basis, 8 six-basis, 13 seven-basis). These include mubF6_s5:000|001|002|004|010, one of round one's two configurations without bounds; it now has an exact bound of 12 only at G = I, with a sampled minimum of 10 elsewhere. F3 sampled 4 directions per orbit and nothing below t = 0.1.
  - Z: 23 classes with nonempty W, 13 of them dead at I with W not containing I/3. Z5's sample coverage is thinner than stated: 873 distinct points rather than 1,008, 1 to 34 per class rather than 29 to 35, and 47 distinct points exactly outside W, where the bound is vacuous.
  Covers can drop on lower-dimensional strata (as at I/3), so samples cannot exclude isolated low points.
  *Suggested action:* Apply the same region-valid tools (N's robust CG on W''; Z/E2 W-persistent cliques with single-word duals) to the 23 F3 orbits, mubF6_s5:000|001|002|004|010 first (target > 7), and to the 23 Z6c classes, the 13 that are dead at I first.
- **medium** (Z, F1, F2): Contradiction at I/3 for the Fourier class (eis3_0:Z6c_01_o6 = mubF6_s6:000|...|005). Z5 says the exact bound there is only 5 and that round one's 7 is merely numerical. But round2/fourier/landscape/point_clique.json records a 7-word clique at I/3, words [4,24,36,396,737,1081,1379], with a complete clique search over 228 candidates; this is numerical and the F1-2 skeptics accept it. And F2-1's exact ball theorem (radius 1/5 around I/3) already gives at least 7 exactly at I/3.
  *Suggested action:* Amend Z5 to say the bound at I/3 is at least 7 (exact, via F2-1). Optionally certify F1's 7-clique with Z's separator code at a larger entry bound, to measure how weak Z's exact clique search is.
- **medium** (F3, N, E2, Z, E1): Every 'W = {I/3}' classification is numerical: F3's 6 orbits (really 5 configurations, since the 4-MUB set is counted twice), N's 16, E2's 10 (plus 2 grey-zone orbits), and Z's 4-MUB class. The tracks say the dual is too degenerate to round. E1 nevertheless proved W = {I/3} exactly for its orbit, with tight traceless single-word duals that are PSD on the word's planes, sum to zero with positive weights and span the traceless space.
  *Suggested action:* Apply E1's construction (make_cert_W) to the 4-MUB set first. That would make the 4x11 exclusion for four MUBs exact at every state, the configuration of Titov's 4x12. Then do the other W = {I/3} configurations; this upgrades their any-state verdicts from numerical to 'exact at G = I plus exact W'.

## Files

- `round2/phasecopy/results.json`
- `round2/phasecopy/verify_certs.py`
- `round2/phasecopy/certs/`
- `round2/phasecopy/certs/pairsW_target.json`
- `round2/phasecopy/certs/pairsI_target.json`
- `round2/phasecopy/certs/pointsG_target.json`
- `round2/phasecopy/data/z6c_classes.json`
- `round2/phasecopy/data/scan_0.jsonl`
- `round2/phasecopy/data/scan_1.jsonl`
- `round2/phasecopy/data/`
- `round2/phasecopy/logs/verify_certs.log`
- `round2/phasecopy/common.py`
- `round2/phasecopy/qw.py`
- `round2/phasecopy/fastcone.py`
- `round2/phasecopy/dedup.py`
- `round2/phasecopy/scan.py`
- `round2/phasecopy/cert_gen.py`
- `round2/phasecopy/cert_batch.py`
- `round2/phasecopy/rescan.py`
- `round2/phasecopy/clique_lb.py`
- `round2/phasecopy/do_pairs.py`
- `round2/phasecopy/do_pairsW.py`
- `round2/phasecopy/wgraph.py`
- `round2/phasecopy/wext.py`
- `round2/phasecopy/wext_batch.py`
- `round2/phasecopy/wpoints.py`
- `round2/phasecopy/batch_pairs.py`
- `round2/phasecopy/probe_c000.py`
- `round2/phasecopy/cgz.py`
- `round2/phasecopy/subset_lb.py`
- `round2/phasecopy/sclique.py`
- `round2/phasecopy/farpairs.py`
- `round2/phasecopy/triples_c000.py`
- `round2/phasecopy/make_results.py`
- `round2/phasecopy/summarize.py`
- `round2/phasecopy/replay.sh`

## Open issues

- Bounds valid at every state were proved for only 4 classes: the target (at least 8 settings), eis21_23:Z6c_13 (at least 9), eis21_23:Z6c_25 and eis19_16:Z6c_15 (at least 8 each). The other 24 classes with nonempty W, and the Fourier class, have exact bounds only at G = I (where they apply) and at 29–35 exact sample points of W. The search for words incompatible on all of W (wgraph.py) was not run on them, for lack of time.
- Fourier class (eis3_0:Z6c_01_o6 = mubF6_s6:000|...|005, round one's lead #1): the exact bound at I/3 is only 5 (pairwise-incompatible words). The value 7 there is round one's numerical fractional cover, not recomputed. A cap-2 word-set search at I/3 found sets of at most 9 words, but a bound of 7 needs 13 (data/extra_cap2_c000.json); a fractional clique-cover run (sclique.py) was stopped without a result. A 7x6 game at some non-maximal state outside the 48 sampled points is not excluded.
- 4-MUB class: W = {I/3} is numerical (support about 2e-9). So 4x11 is excluded exactly at I/3 but only numerically at other states.
- The searches stop at a fixed size: 8 at W points, 12 at I/3 for the alive classes, 10 for the target at I and W points, 7–9 for the any-state cliques. The reported bounds are therefore lower bounds, not cover numbers. No upper bounds (integer covers) were computed for these classes.
- Sample points left uncertified (first-generation separator SDP with entry bound 50, before the larger-bound retry was added): Fourier class 6 of 35, class 30 5 of 34, class 36 5 of 34, class 51 1 of 34, target 1 of 35. At those points the pairwise-incompatible word sets were numerically at least 8 (at least 10 for the target), but there is no exact certificate.
- Certificates are proved for the class representatives, rebuilt exactly from seed and generator. Carrying them to the other member configurations, and to the equivalent round-one configurations, uses floating-point monomial maps (rays matched to 1e-7), not exact maps.
- W extents, support values, max lambda_min and the sample points are numerical (CVXPY/Clarabel cutting planes). Words that cannot be excluded at I/3 were detected numerically; every dead class nevertheless has an exact certificate for one such word.
- Full column generation at I for the target (cgz.py) was stopped after one iteration: pricing over 2,187 words was too slow, and the Farley bound reached only 1.006 (data/cg_target_I.json). A 40-word subset LP gave 5.28 (data/sub_test161_K40.json). Both are superseded by the exact bounds from pairwise-incompatible words. cg_sym/cg_farley fractional covers were not recomputed for any class.
- Process cap: a second copy of one batch launcher started by accident and ran a fourth CPU-bound process for about 1 minute before it was killed. Each batch also had an idle parent process waiting on its worker.
- Round-one numerical results for the 69 equivalent classes (for example fractional cover 7 at I for the Fourier class, W = {I/3} for the 4 MUBs) are quoted, not recomputed, except where this track made them exact (W-emptiness of all 67 old W-empty classes; at least 12 at I for the 4 MUBs).
