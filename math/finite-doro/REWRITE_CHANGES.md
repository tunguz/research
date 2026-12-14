# Change log for `finite-doro-rewrite.tex`

This file lists every difference between the rewrite and `finite-doro.tex` that a
referee would need to check. The original paper, `lean/`, `verification/`, `README.md`
and `SHA256SUMS` are untouched.

The rewrite is expository. It proves the same theorem by the same route, cites the same
sources, and adds no result. Line numbers below refer to `finite-doro.tex`. Statement
numbers are those of the rewrite unless marked "old".

## 1. What to check, in order of importance

| Kind of change | Where | Needs checking? |
| --- | --- | --- |
| A proof takes different steps | Section 2 | Yes, each one |
| A statement is worded differently | Section 3 | Yes, briefly |
| A repeated argument became a lemma | Section 4 | Once per lemma |
| A compressed step was written out | Section 5 | Skim |
| Order, numbering, introduction, table | Section 6 | No mathematics |

How the rewrite was checked is in Section 8.

## 2. Proofs whose steps differ

### 2.1 Section 4 (old Section 6): G in place of Γ, supports through preimages

This is the largest change and the first thing to check.

- **Original.** Γ = G/C_G(X) acts faithfully on X. Γ_0 is shown to be a 3-group by a
  block unitriangular argument (lines 771 to 772), so that it acts trivially on every
  simple module and supports can be defined through J = Γ/Γ_0.
- **Rewrite.** G acts on every layer directly. G_0 is the common kernel of G on the
  ordinary constituents of X, π: G → K³ is the coordinate map with kernel G_0, and
  the support of a simple module is defined through the preimages D̃_i = π^{-1}(D_i)
  (Definition 4.5). The paragraph showing Γ_0 is a 3-group is gone.
- **Why nothing is lost.** D̃_i contains G_0. So "D̃_0 acts trivially" already says
  that the action factors through J/D_0 (used in Lemma 4.7), and empty support already
  says that G' ≤ D̃_0 D̃_1 D̃_2 acts trivially (used in the final proof). These are the
  two places where the original needed Γ_0 to act trivially.
- **One new step this needs.** The layers must be admissible over G, not over a
  quotient. The original gets admissibility over G/γ_{i+1}(N) and passes down to Γ
  (lines 722 to 725). The rewrite passes up to G, using the converse direction of
  Lemma 2.6(c): if Q acts trivially on U and U is admissible for G/Q, then U is
  admissible for G. The proof is three lines: the triality product of a translation
  of the split extension U⋊G dies in G and in U⋊(G/Q), and the two kernels U and Q
  meet trivially.
- **Agreement with Lean.** `lean/DoroPilot/Passage.lean` defines `support` through a
  coordinate map on G in this way (`DTriv`). The `Tower` structure in `LastFactor.lean`
  asks for admissibility over G, and the comment before `tower_false` notes that
  faithfulness on X is not needed.
- **Also dropped** from old Proposition 5.2 (lines 719 to 725): the sentences that pass
  the action and admissibility from G to Γ.

### 2.2 Proposition 3.4 (last part of old Proposition 5.2), the last layer

- **Original.** For every nonzero simple Γ⋊S-submodule V of Λ_d: V^Γ = 0, and V^+
  contains no nonzero Γ-submodule.
- **Rewrite.** For Λ_d itself: Λ_d^G = 0 and P_G(Λ_d) = 0.
- **Proof.** Word for word the original (lines 727 to 742) with V replaced by Λ_d.
  The block is the Λ_d-orbit of 1 instead of the V-orbit of 1.
- **Note.** This is formally a stronger statement. The final proof uses it only for a
  minimal combined submodule, as before. To restore the original form, restrict the
  statement to V.

### 2.3 Theorem 6.5 (old Theorem 4.6), fixed vectors

The rewrite splits the proof into five steps and drops faithfulness.

- **No faithful image.** The original minimizes dim V "and make[s] G faithful on V"
  (line 483), then restores faithfulness twice (lines 499 and 520). The rewrite
  minimizes dim V over all finite G = [G,S] and never passes to a faithful image.
  Faithfulness was used once, at the end (line 526): "Faithfulness gives M = 1 and
  G ≅ C_3". The rewrite says instead that G acts on V through G/M, which has order
  three, so V has a nonzero fixed vector (Lemma 2.8(a)).
- **Step 2 proves E_m = 0 only for W.** The original proves it for every proper
  combined submodule (lines 495 to 501) and uses it only for W.
- **Step 5.** The original says K fixes v·kM pointwise and S acts trivially on M/K,
  so each vh lies in E(V) (lines 523 to 525). The rewrite writes the computation:
  (vh)s = (vs)h^s = ±v(h^s h^{-1})h = ±vh, since h^s h^{-1} ∈ K fixes v. It does not
  need K to fix v·kM.
- **Unchanged.** Step 1 (G = [G,S(m)]) is the original argument at lines 490 to 493.

### 2.4 Theorem 4.2(a) (old Theorem 4.7, kernel assertion)

- **Original (lines 543 to 560).** Choose X of least dimension "across all groups in
  the stated class", take G faithful, and after each quotient factor out the action
  kernel B_0 ≤ B to restore faithfulness.
- **Rewrite.** Fix G. Take X of least dimension among the cyclic marked admissible
  modules for this G that violate the assertion. No faithful image and no B_0.
- **Shared step stated once.** The original uses the same minimality argument twice
  (lines 553 to 557 and 559 to 560). The rewrite states it once as display (2): every
  nonzero combined submodule of X has an ordinary constituent with kernel B.
- **Why this is allowed.** Theorem 6.5 holds for every finite G = [G,S], faithful or
  not, so nothing in the proof needs G to act faithfully.

### 2.5 Lemma 5.5 (old Lemma 3.2), normal subgroups of order prime to three

- **Original (lines 174 to 187).** For each type ω occurring in v, take its kernel
  B_ω ≤ A, pass to G/B_ω, and get [A,G] ≤ B_ω. Only at the end observe that vG stays
  in the isotypic spaces occurring in v, so that these kernels control all of V.
- **Rewrite.** The same observation comes first (Step 2): only types occurring in v
  appear in V, so [A,S] acts trivially on V. Then Step 3 uses one kernel, B = the kernel
  of A on V, and one quotient G/B.
- **Why it is the same argument.** B is the intersection of the B_ω. The centralizing
  step is the one at lines 179 to 183, now Lemma 2.3(c).

## 3. Statements worded differently

| New | Old | Difference |
| --- | --- | --- |
| Theorem 4.1 | Lemma 4.1 | Called a theorem. Same statement. |
| Theorem 4.2 | Theorem 4.7 | Split into (a) and (b). "Ordinary multiplicity one" is now "each is a simple kG-module". The hypothesis that G = [G,S] is finite with triality, a standing assumption in the original, is in the statement. |
| Lemma 2.6(c) | Line 73 | The original says passing to the faithful image preserves admissibility. The rewrite states both directions. See 2.1. |
| Lemma 2.7 | Lemma 2.2 | The section is written A_1/A_0 with A_0, A_1 normal and S-stable, and is admissible over B itself. The original passes to a quotient of B. See 2.1. |
| Lemma 5.1 | Lines 75 to 82 and 487 to 490 | The criterion is a numbered lemma. Part (c), that an admissible V stays admissible for the frame of m, is taken from the proof of old Theorem 4.6. |
| Lemma 6.2 | Lemma 4.3 | Three parts. Part (c) is the map b, which the original defines inside the proof and cites from the proof of old Theorem 4.6 (line 506). |
| Lemma 6.3 | Lemma 4.4 | Parts (a) and (b). Same hypotheses. |
| Propositions 3.2, 3.3, 3.4 | Proposition 5.2 | One proposition became three. See 2.1 and 2.2. |
| Proposition 4.4, Definition 4.5, Lemma 4.6, Proposition 4.8 | Prose of Section 6 | Unnumbered paragraphs became numbered statements. See 2.1. |
| Lemma 5.6 | Inside the proof of Lemma 3.3 | The Zorn matrix computation (lines 217 to 233) is a lemma of its own. Text unchanged. |
| Corollary 5.3 | Preamble of Section 3 | Lines 114 to 121 became a corollary. |

## 4. Repeated arguments that became lemmas

Each of these replaces an argument the original writes out several times. The proof of
each new lemma is the original argument.

| New lemma | Content | Original occurrences (lines) |
| --- | --- | --- |
| Lemma 2.2 | Facts on M(G) and [G,S], including m^n ∈ M(G) and lifting of translations | 55 to 59, 242 to 247, 403 to 404 |
| Lemma 2.3(a) | If σ acts trivially or as a scalar, so does ρ | 493, 518, 549 |
| Lemma 2.3(b) | If S acts by scalars, [G,S] acts trivially | 336, 375 |
| Lemma 2.3(c) | A normal subgroup fixed pointwise by S is centralized by [G,S] | 179 to 183, 257 |
| Lemma 2.6 | Admissibility passes to submodules, quotients, S-subgroups, faithful images | 73, 106 |
| Lemma 2.8 | Fixed vectors of 3-groups; a normal 3-subgroup acts trivially on simple modules | 62, 293 to 295, 356 to 357, 451, 527, 772 |
| Lemma 2.9(a) | Two ρ-orbits interchanged by σ give a vector y − yσ of E | 420 to 426, 566 to 568, 793, 811 |
| Lemma 2.9(b) | A negative vector z in a σ-stable component gives z + zρ + zρ² in E | 432 to 435, 572 to 573, 795, 811 |
| Lemma 2.10 | A combined-simple module is ordinary semisimple with one S-orbit of components | 563 to 564, 791, 810 |
| Lemma 2.11 | One or three components when E(U) = 0; shape in the case of three | 562 to 577, 790 to 795, 810 to 811 |

## 5. Compressed steps written out

No new idea in any of these. Each adds the sentence a reader would otherwise supply.

- **Lemma 2.2, proof.** Two one-line verifications are added. First, [G,S] is normal
  and S-stable, which the original states without proof (line 56). Second, group and
  loop powers of a translation agree, which the original attributes to Grishkov and
  Zavarnitsine, "Sylow's theorem", Section 3, Lemma 2. One reviewer could not find
  that assertion in the arXiv version of that lemma (which gives equal orders), so the
  rewrite proves it from part (b): m·m^j = m^j (m^ρ m^{ρ²})^{-1} = m^{j+1}. The
  authors may want to check the journal version and adjust the citation.
- **Lemma 2.2(d).** The identity m^n = [(m^ρ)^n, σ] is stated at lines 403 to 404 "by
  commutation and the triality norm". The one-line computation is now displayed.
- **Lemma 3.1.** The proof has three labelled steps. Text otherwise unchanged. The TODO
  about the exact lemma number in Bruck's survey is still in the source.
- **Proposition 3.2(c).** N is S-stable since (t^g)^s = (t^s)^{g^s}.
- **Proposition 3.3(b).** The two commutator identities are displayed.
- **Proposition 4.4.** The space Y_0 is built inside gr X, the direct sum of the factors
  of a combined composition series. The original says "the direct sum of the summands
  U_0 over all such factors" (line 776) without naming the ambient module. Both
  equivariance formulas for π are displayed.
- **Lemma 4.6(a).** The rule supp(Yρ) = supp(Y) + 1, supp(Yσ) = −supp(Y), which the
  original uses as "replacing that type by an S-conjugate" (line 790) and "the support
  is S-invariant" (line 813).
- **Proof of Theorem 1.1.** Two reasons added: ρ is a commutator in S (why an abelian
  Aut(H) makes ρ trivial), and |H| is prime to three (why m³ = 1 gives m = 1).
- **Lemma 5.7.** Three labelled steps. The lift of order prime to three is m^e with
  e ≡ 0 mod 3^a and e ≡ 1 mod r, as in the original.
- **Lemma 6.1.** "Δ and Φ reverse the two Σ-eigenspaces" (line 315) now has its
  reason: ΣΔΣ = R^{-1} − I = −Δ because Δ² = 0.
- **Lemma 6.2.** Four labelled steps, same order as the original.
- **Lemma 6.3(a).** An explicit choice: g = m^{r²}, where r is the prime-to-three part
  of |m|. The original says "choose a power which retains the 3-part and kills the
  prime-to-three part".
- **Theorem 6.5.** Citations added for the admissibility of u·kG and v·kK
  (Lemma 2.6), for T ≠ 0 (Lemma 6.2(b)), and for the dimension of v·kK.
- **Theorem 4.2(a).** P + Pρ + Pρ² is S-stable because Pσ = P.

## 6. Changes with no mathematical content

- **Order.** Loop section and final contradiction first (Sections 3 and 4), module
  theory after (Sections 5 and 6). Theorems 4.1 and 4.2 are stated in Section 4 and
  proved at the ends of Sections 5 and 6. Sections 5 and 6 do not use Sections 3 and 4.
- **Introduction.** New: a four-step outline, a dependency figure, and a list of the
  four deep inputs with the place each is used. The paragraph on de Man's preprint is
  unchanged.
- **Abstract.** One sentence added, saying that the proof depends on the classification
  of finite simple groups. The original mentions this only in Section 7.
- **Definitions.** Terms the original uses before or without defining them are now
  defined: combined-simple, ordinary constituent, type, kernel of a type, sign line,
  positive line, positive core, frame, S-simple, S-conjugate types. "Triality-generated"
  (line 483) is replaced by "G = [G,S]".
- **Notation.** M_x = L_x R_x is defined with the loop conventions. The coordinate map
  is named π. The symbol S(m) is used for the frame throughout (the original has both
  S(m) and S_m). "S-translates" of elements and subspaces are called "S-conjugates".
- **Numbering.** Definitions, lemmas, propositions and theorems share one counter per
  section. Criterion (1) keeps its number.
- **Appendix A.** New. One table gives, for each statement, the earlier number, the
  new number, and a Lean declaration with its file. The Lean documentation cites the
  earlier numbers and calls them "draft of 6 December 2026"; `finite-doro.tex`, dated
  13 December, has the same numbering. Four remarks under the table record the
  reformulations of Section 2 above.
- **Section 7.** Text unchanged, plus a pointer to the table and one sentence saying
  that the standalone library takes Theorem 5.8 as the hypothesis `Q0`.
- **Date.** 14 December 2026.

## 7. Left for the authors

- **Acknowledgments.** Unchanged. They do not mention this revision pass.
- **Bruck citation.** The TODO at lines 630 to 631 of the original is still open.
- **Citation for Lemma 2.2(a).** See the first item of Section 5.
- **`README.md` and `SHA256SUMS`.** Not updated. They describe `finite-doro.tex` and
  `finite-doro.pdf`, which are unchanged. If the rewrite replaces the original, both
  need regenerating, and the Lean documentation keeps the old numbering (hence the table
  in Appendix A).

## 8. How the rewrite was checked

- **Build.** `latexmk -pdf` runs with no errors, no undefined references and no
  overfull or underfull boxes. 24 pages, against 14 for the original.
- **Mathematics.** Two independent reviews compared the rewrite with the original line
  by line and recomputed every step by hand, one for Sections 1 to 4 and one for
  Sections 5 and 6 and the table. Neither found an error. Their requests for missing
  citations and clearer wording are all applied.
- **Not done.** The Lean project was not rebuilt, since no Lean file changed. Nobody
  has compared the rewrite with the journal versions of the cited papers.
