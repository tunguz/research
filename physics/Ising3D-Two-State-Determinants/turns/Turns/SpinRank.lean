import Turns.Pressure
import Turns.Matches
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Rank certificates for the spinor exclusion

The input ranks in `research/directional_turns/spinor.md` are hypotheses. Here the
spaces are subspaces of ℚ[a,m,p,q,H]. We use the dimension of the image in
the quotient so the same calculation works for both the full weight space
and the subspace independent of H. The modular rank transfer applies to
integer matrices after clearing denominators.
-/

noncomputable section

namespace Turns.SpinRank

section Modular

variable {m n : Type*} [Finite m] [Finite n]

/-- Choosing independent spanning rows, then columns, gives a maximal nonsingular minor. -/
theorem exists_full_rank_minor {K : Type*} [Field K] (M : Matrix m n K) :
    ∃ (r : Fin M.rank → m) (c : Fin M.rank → n), (M.submatrix r c).det ≠ 0 := by
  classical
  obtain ⟨ι, a, ha, sa, ia⟩ := exists_linearIndependent' K M.row
  have : Finite ι := Finite.of_injective a ha
  let : Fintype ι := Fintype.ofFinite ι
  have ha' : Fintype.card ι = M.rank := by
    rw [← finrank_span_eq_card ia, sa, M.finrank_span_range_row]
  let r : Fin M.rank → m := a ∘ (Fintype.equivFinOfCardEq ha').symm
  let N := M.submatrix r id
  have hr : N.rank = M.rank := by
    have h : LinearIndependent K N.row := ia.comp _ (Fintype.equivFinOfCardEq ha').symm.injective
    rw [h.rank_matrix, Fintype.card_fin]
  obtain ⟨κ, b, hb, sb, ib⟩ := exists_linearIndependent' K N.col
  have : Finite κ := Finite.of_injective b hb
  let : Fintype κ := Fintype.ofFinite κ
  have hb' : Fintype.card κ = M.rank := by
    rw [← finrank_span_eq_card ib, sb, N.finrank_span_range_col, hr]
  let c : Fin M.rank → n := b ∘ (Fintype.equivFinOfCardEq hb').symm
  have hc : LinearIndependent K (M.submatrix r c).col :=
    ib.comp _ (Fintype.equivFinOfCardEq hb').symm.injective
  exact ⟨r, c, ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_col_iff_isUnit.mp hc)).ne_zero⟩

/-- A rank computed modulo a prime lower-bounds rational rank after clearing denominators. -/
theorem rank_mod_le_rank_rat (M : Matrix m n ℤ) (p : ℕ) [Fact p.Prime] :
    (M.map (Int.castRingHom (ZMod p))).rank ≤ (M.map (Int.castRingHom ℚ)).rank := by
  obtain ⟨r, c, h⟩ := exists_full_rank_minor (M.map (Int.castRingHom (ZMod p)))
  have hn : (M.submatrix r c).det ≠ 0 := by
    intro hz
    rw [Matrix.submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det, hz, map_zero] at h
    exact h rfl
  have hq : ((M.map (Int.castRingHom ℚ)).submatrix r c).det ≠ 0 := by
    rw [Matrix.submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    simpa using hn
  exact le_trans (by rw [Matrix.rank_of_det_ne_zero hq, Fintype.card_fin])
    (Matrix.rank_submatrix_le _ r c)

end Modular

open Module MvPolynomial

section Rank

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- Rank-nullity with both subspaces regarded inside the original ambient spaces. -/
theorem rank_projection (U : Submodule K V) [FiniteDimensional K U] (P : V →ₗ[K] W) :
    finrank K (U.map P) + finrank K (U ⊓ LinearMap.ker P : Submodule K V) = finrank K U := by
  have h := (P.domRestrict U).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
      ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype] at h
  exact h

/-- An increase in projected rank that accounts for the full dimension gap
leaves no new vectors in the kernel. The codomain can be infinite-dimensional. -/
theorem projection_squeeze {U T : Submodule K V} [FiniteDimensional K T]
    (h : U ≤ T) (P : V →ₗ[K] W)
    (hgap : finrank K T + finrank K (U.map P) ≤ finrank K U + finrank K (T.map P)) :
    U ⊓ LinearMap.ker P = T ⊓ LinearMap.ker P := by
  have := Submodule.finiteDimensional_of_le h
  apply Submodule.eq_of_le_of_finrank_le (inf_le_inf_right _ h)
  have hu := rank_projection U P
  have ht := rank_projection T P
  omega

end Rank

/-! ## The polynomial ring and the two witnesses -/

abbrev Poly := MvPolynomial (Fin 5) ℚ

/-- Variables are ordered as `a,m,p,q,H`. -/
def weights (i : Fin 5) : ℕ := if i.val < 2 then 1 else 2

/-- Auxiliary degree, ignoring both the straight variable and the homogenizer. -/
def jetWeight (i : Fin 5) : ℕ :=
  if i.val = 0 ∨ i.val = 4 then 0 else weights i

theorem jetWeight_eq (e : Fin 5 →₀ ℕ) :
    Finsupp.weight jetWeight e = e 1 + 2 * (e 2 + e 3) := by
  simp only [Finsupp.weight_eq_sum, Fin.sum_univ_succ, Finset.univ_eq_empty,
    Finset.sum_empty, nsmul_eq_mul]
  change e 0 * 0 + (e 1 * 1 + (e 2 * 2 + (e 3 * 2 + (e 4 * 0 + 0)))) = _
  omega

def H : MvPolynomial (Fin 5) ℚ := X 4

/-- The normalized fourth trace from the spinor calculation. -/
def S4 : MvPolynomial (Fin 5) ℚ :=
  C (-16) * (X 1 ^ 4 - C 6 * X 1 ^ 2 * (X 2 + X 3) + (X 2 + X 3) ^ 2)

/-- Keep precisely the terms of auxiliary degree at most nine. -/
def jet : MvPolynomial (Fin 5) ℚ →ₗ[ℚ] MvPolynomial (Fin 5) ℚ :=
  ∑ n ∈ Finset.range 10, weightedHomogeneousComponent jetWeight n

theorem jet_coeff (f : MvPolynomial (Fin 5) ℚ) (e : Fin 5 →₀ ℕ) :
    (jet f).coeff e = if Finsupp.weight jetWeight e ≤ 9 then f.coeff e else 0 := by
  simp only [jet, LinearMap.sum_apply, coeff_sum, coeff_weightedHomogeneousComponent]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range, Nat.lt_succ_iff]

private theorem S4_weighted (w : Fin 5 → ℕ) (hm : w 1 = 1) (hp : w 2 = 2) (hq : w 3 = 2) :
    IsWeightedHomogeneous w S4 4 := by
  have m := isWeightedHomogeneous_X ℚ w 1
  have p := isWeightedHomogeneous_X ℚ w 2
  have q := isWeightedHomogeneous_X ℚ w 3
  rw [hm] at m
  rw [hp] at p
  rw [hq] at q
  exact (((m.pow 4).sub (((m.pow 2).C_mul 6).mul (p.add q))).add
    ((p.add q).pow 2)).C_mul (-16)

theorem S4_homogeneous : IsWeightedHomogeneous weights S4 4 :=
  S4_weighted weights rfl rfl rfl

theorem witness26_weight : IsWeightedHomogeneous weights (H ^ 11 * S4) 26 :=
  ((isWeightedHomogeneous_X ℚ weights 4).pow 11).mul S4_homogeneous

theorem witness34_weight : IsWeightedHomogeneous weights (H ^ 11 * S4 ^ 3) 34 :=
  ((isWeightedHomogeneous_X ℚ weights 4).pow 11).mul (S4_homogeneous.pow 3)

/-- The degree-34 witness has auxiliary degree 12, outside the projection. -/
theorem jet_witness : jet (H ^ 11 * S4 ^ 3) = 0 := by
  have hw : IsWeightedHomogeneous jetWeight (H ^ 11 * S4 ^ 3) 12 :=
    ((isWeightedHomogeneous_X ℚ jetWeight 4).pow 11).mul
      ((S4_weighted jetWeight rfl rfl rfl).pow 3)
  ext e
  rw [jet_coeff]
  change _ = 0
  split
  · exact hw.coeff_eq_zero e (by omega)
  · rfl

/-- Weight-n part of the five-variable polynomial ring. -/
abbrev space (n : ℕ) : Submodule ℚ Poly :=
  weightedHomogeneousSubmodule ℚ weights n

instance space_finite (n : ℕ) : FiniteDimensional ℚ (space n) :=
  Module.Finite.iff_fg.mpr (weightedHomogeneousSubmodule_fg ℚ weights (by
    intro i
    unfold weights
    split <;> decide) n)

/-- Relations in U, equivalently the kernel of the map to the quotient on U. -/
abbrev rels (U : Submodule ℚ Poly) (I : Ideal Poly) :=
  U ⊓ I.restrictScalars ℚ

/-- Image of U in the quotient ring. -/
abbrev classes (U : Submodule ℚ Poly) (I : Ideal Poly) :=
  U.map (I.restrictScalars ℚ).mkQ

/-- Dimension left over after imposing the relations. -/
def hilbert (U : Submodule ℚ Poly) (I : Ideal Poly) : ℕ :=
  finrank ℚ (classes U I)

theorem hilbert_add_rank (U : Submodule ℚ Poly) [FiniteDimensional ℚ U] (I : Ideal Poly) :
    hilbert U I + finrank ℚ (rels U I) = finrank ℚ U := by
  have h := rank_projection U (I.restrictScalars ℚ).mkQ
  rw [Submodule.ker_mkQ] at h
  exact h

/-- Lower bound from the image after any linear projection. -/
theorem projected_lower (U : Submodule ℚ Poly) [FiniteDimensional ℚ U] (I : Ideal Poly)
    (P : Poly →ₗ[ℚ] Poly) :
    finrank ℚ (U.map P) ≤ hilbert U I + finrank ℚ ((rels U I).map P) := by
  have hu := rank_projection U P
  have hi := rank_projection (rels U I) P
  have hh := hilbert_add_rank U I
  have hle : rels U I ⊓ LinearMap.ker P ≤ U ⊓ LinearMap.ker P :=
    inf_le_inf_right _ inf_le_left
  have hm := Submodule.finrank_mono hle
  omega

/-- Once S₄ is adjoined, both witnesses are relations. -/
def enlarge (I : Ideal Poly) := I ⊔ Ideal.span {S4}

theorem le_enlarge (I : Ideal Poly) : I ≤ enlarge I := le_sup_left

theorem S4_mem_enlarge (I : Ideal Poly) : S4 ∈ enlarge I :=
  (Ideal.span_singleton_le_iff_mem _).mp le_sup_right

theorem rels_le_enlarge (U : Submodule ℚ Poly) (I : Ideal Poly) :
    rels U I ≤ rels U (enlarge I) := by
  exact fun _ hx => ⟨hx.1, le_enlarge I hx.2⟩

/-- At weight 26 the dimension bounds force equality even without projection. -/
theorem order16_mem (I : Ideal Poly)
    (hI : hilbert (space 26) I ≤ 371) (hJ : 371 ≤ hilbert (space 26) (enlarge I)) :
    H ^ 11 * S4 ∈ I := by
  have he : rels (space 26) I = rels (space 26) (enlarge I) := by
    apply Submodule.eq_of_le_of_finrank_le (rels_le_enlarge _ _)
    have hi := hilbert_add_rank (space 26) I
    have hj := hilbert_add_rank (space 26) (enlarge I)
    omega
  have hm : H ^ 11 * S4 ∈ rels (space 26) (enlarge I) :=
    ⟨witness26_weight, (enlarge I).mul_mem_left _ (S4_mem_enlarge I)⟩
  rw [← he] at hm
  exact hm.2

/-- The projected rank gap at weight 34 already exhausts the possible
dimension difference between J and I, so the witness lies in I. -/
theorem order14_mem (I : Ideal Poly)
    (hI : hilbert (space 34) I ≤ 501) (hJ : 491 ≤ hilbert (space 34) (enlarge I))
    (hpi : finrank ℚ ((rels (space 34) I).map jet) = 530)
    (hpj : finrank ℚ ((rels (space 34) (enlarge I)).map jet) = 540) :
    H ^ 11 * S4 ^ 3 ∈ I := by
  have hi := hilbert_add_rank (space 34) I
  have hj := hilbert_add_rank (space 34) (enlarge I)
  have he := projection_squeeze (rels_le_enlarge (space 34) I) jet (by omega)
  have hm : H ^ 11 * S4 ^ 3 ∈ rels (space 34) (enlarge I) ⊓ LinearMap.ker jet :=
    ⟨⟨witness34_weight, (enlarge I).mul_mem_left _ <|
      (enlarge I).pow_mem_of_mem (S4_mem_enlarge I) _ (by decide)⟩,
      LinearMap.mem_ker.mpr jet_witness⟩
  rw [← he] at hm
  exact hm.1.2

/-! ## Decomposition by powers of H -/

/-- Count the exponent of the homogenizer. -/
def hWeight (i : Fin 5) : ℕ := if i.val = 4 then 1 else 0

theorem hWeight_eq (e : Fin 5 →₀ ℕ) : Finsupp.weight hWeight e = e 4 := by
  simp only [Finsupp.weight_eq_sum, Fin.sum_univ_succ, Finset.univ_eq_empty,
    Finset.sum_empty, nsmul_eq_mul]
  change e 0 * 0 + (e 1 * 0 + (e 2 * 0 + (e 3 * 0 + (e 4 * 1 + 0)))) = _
  omega

def atOne : Poly →ₐ[ℚ] Poly :=
  aeval (fun i => if i.val = 4 then 1 else X i)

/-- Extract the coefficient of `H^n`, regarding it as an `H`-free polynomial. -/
def extract (n : ℕ) : Poly →ₗ[ℚ] Poly :=
  atOne.toLinearMap.comp (weightedHomogeneousComponent hWeight n)

theorem S4_hfree : IsWeightedHomogeneous hWeight S4 0 := by
  have m := isWeightedHomogeneous_X ℚ hWeight 1
  have p := isWeightedHomogeneous_X ℚ hWeight 2
  have q := isWeightedHomogeneous_X ℚ hWeight 3
  exact (((m.pow 4).sub (((m.pow 2).C_mul 6).mul (p.add q))).add
    ((p.add q).pow 2)).C_mul (-16)

theorem atOne_hfree {p : Poly}
    (hp : IsWeightedHomogeneous hWeight p 0) : atOne p = p := by
  calc
    atOne p = aeval X p := by
      rw [atOne, aeval_eq_eval₂Hom, aeval_eq_eval₂Hom]
      refine eval₂Hom_congr' rfl ?_ rfl
      intro i hi _
      refine ite_eq_right ?_
      intro hi4
      obtain ⟨e, he, hei⟩ := (mem_vars_iff_mem_support i).mp hi
      have hi' : i = 4 := Fin.ext hi4
      apply Finsupp.mem_support_iff.mp hei
      rw [hi', ← hWeight_eq]
      exact hp (mem_support_iff.mp he)
    _ = p := aeval_X_left_apply p

theorem extract_H_mul {p : Poly}
    (hp : IsWeightedHomogeneous hWeight p 0) (i j : ℕ) :
    extract i (H ^ j * p) = if i = j then p else 0 := by
  have hj : IsWeightedHomogeneous hWeight (H ^ j * p) j := by
    have hH : IsWeightedHomogeneous hWeight H 1 := isWeightedHomogeneous_X ℚ hWeight 4
    simpa using (hH.pow j).mul hp
  change atOne (weightedHomogeneousComponent hWeight i (H ^ j * p)) = _
  by_cases h : i = j
  · subst i
    have h1 : atOne H = 1 := by simp [atOne, H]
    rw [hj.weightedHomogeneousComponent_same, map_mul, map_pow, h1, one_pow,
        one_mul, atOne_hfree hp, ite_eq_left rfl]
  · rw [hj.weightedHomogeneousComponent_ne i h, map_zero, ite_eq_right h]

/-- The ideal generated by `H`-free polynomials is closed under coefficient extraction. -/
theorem extract_mem {s : Set Poly}
    (hs : ∀ p ∈ s, IsWeightedHomogeneous hWeight p 0)
    {f : Poly} (hf : f ∈ Ideal.span s) (i : ℕ) :
    extract i f ∈ Ideal.span s := by
  suffices h : ∀ g, extract i (g * f) ∈ Ideal.span s by simpa using h 1
  change f ∈ Submodule.span Poly s at hf
  induction hf using Submodule.span_induction with
  | mem p h =>
    intro g
    change atOne (weightedHomogeneousComponent hWeight i (g * p)) ∈ _
    rw [weightedHomogeneousComponent_mul_of_isWeightedHomogeneous_right (hs p h)
      (Nat.zero_le i), map_mul, atOne_hfree (hs p h)]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span h)
  | zero => simp
  | add x y _ _ hx hy =>
    intro g
    rw [mul_add, map_add]
    exact (Ideal.span s).add_mem (hx g) (hy g)
  | smul a x _ hx =>
    intro g
    rw [smul_eq_mul, ← mul_assoc]
    exact hx (g * a)

/-! ## Projected four-variable spaces -/

/-- Discard high auxiliary degrees and specialize a = 1. -/
def strip : Poly →ₗ[ℚ] Poly :=
  (aeval (R := ℚ) (fun i : Fin 5 => if i.val = 0 then (1 : Poly)
    else X i)).toLinearMap.comp jet

theorem strip_X_mul (i : ℕ) (p : Poly) :
    strip ((X 0) ^ i * p) = strip p := by
  have hx : IsWeightedHomogeneous jetWeight ((X 0 : Poly) ^ i) 0 := by
    simpa [show jetWeight 0 = 0 from rfl] using (isWeightedHomogeneous_X ℚ jetWeight 0).pow i
  have hj : jet ((X 0) ^ i * p) = jet p * (X 0) ^ i := by
    rw [mul_comm, jet, LinearMap.sum_apply, LinearMap.sum_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [weightedHomogeneousComponent_mul_of_isWeightedHomogeneous_right hx (Nat.zero_le n),
      Nat.sub_zero]
  simp [strip, hj]

/-- Four-variable homogeneous subspace, embedded as polynomials independent of H. -/
abbrev slice (n : ℕ) : Submodule ℚ Poly :=
  weightedHomogeneousSubmodule ℚ weights n ⊓ weightedHomogeneousSubmodule ℚ hWeight 0

theorem weights_eq (e : Fin 5 →₀ ℕ) :
    Finsupp.weight weights e = e 0 + Finsupp.weight jetWeight e + 2 * Finsupp.weight hWeight e := by
  rw [jetWeight_eq]
  simp only [Finsupp.weight_eq_sum, Fin.sum_univ_succ, Finset.univ_eq_empty,
    Finset.sum_empty, nsmul_eq_mul]
  change e 0 * 1 + (e 1 * 1 + (e 2 * 2 + (e 3 * 2 + (e 4 * 2 + 0)))) =
    e 0 + (e 1 + 2 * (e 2 + e 3)) +
      2 * (e 0 * 0 + (e 1 * 0 + (e 2 * 0 + (e 3 * 0 + (e 4 * 1 + 0)))))
  omega

/-- Each retained monomial contains enough powers of `a` for the degree reduction. -/
theorem strip_stable {k : ℕ} (hk : 14 ≤ k) (hle : k ≤ 34) :
    (slice 34).map strip ≤ (slice k).map strip := by
  rintro _ ⟨p, hp, rfl⟩
  rw [p.as_sum, map_sum]
  apply Submodule.sum_mem
  intro e he
  have hw := hp.1 (mem_support_iff.mp he)
  have hh := hp.2 (mem_support_iff.mp he)
  by_cases hj : Finsupp.weight jetWeight e ≤ 9
  · have hs : Finsupp.single 0 (34 - k) ≤ e := by
      rw [Finsupp.single_le_iff]
      have := weights_eq e
      omega
    obtain ⟨d, hd⟩ := exists_add_of_le hs
    rw [hd, map_add, Finsupp.weight_single, show weights 0 = 1 from rfl, nsmul_eq_mul,
      mul_one, Nat.cast_id] at hw
    rw [hd, map_add, Finsupp.weight_single, show hWeight 0 = 0 from rfl, smul_zero,
      zero_add] at hh
    refine ⟨monomial d (p.coeff e), ⟨isWeightedHomogeneous_monomial _ _ _ (by omega),
      isWeightedHomogeneous_monomial _ _ _ hh⟩, ?_⟩
    rw [← strip_X_mul (34 - k), X_pow_eq_monomial, monomial_mul_monomial, one_mul, ← hd]
  · have hz : jet (monomial e (p.coeff e)) = 0 := by
      ext d
      rw [jet_coeff]
      change _ = 0
      split
      · exact (isWeightedHomogeneous_monomial jetWeight e _ rfl).coeff_eq_zero d (by omega)
      · rfl
    simp [strip, hz]

/-- Multiplication by `a` pads the weight of any relation and preserves its projection. -/
theorem strip_relations_mono (I : Ideal Poly) {k n : ℕ} (h : k ≤ n) :
    (slice k ⊓ I.restrictScalars ℚ).map strip ≤
      (slice n ⊓ I.restrictScalars ℚ).map strip := by
  rintro _ ⟨p, ⟨⟨hw, hh⟩, hi⟩, rfl⟩
  refine ⟨X 0 ^ (n - k) * p, ⟨⟨?_, ?_⟩, I.mul_mem_left _ hi⟩, strip_X_mul _ _⟩
  · have hx := ((isWeightedHomogeneous_X ℚ weights 0).pow (n - k)).mul hw
    simpa [show weights 0 = 1 from rfl, nsmul_eq_mul, Nat.sub_add_cancel h] using hx
  · have hx := ((isWeightedHomogeneous_X ℚ hWeight 0).pow (n - k)).mul hh
    simpa [show hWeight 0 = 0 from rfl] using hx

private abbrev JetIndex := Σ t : Fin 5, Fin (t.val + 1) × Fin (10 - 2 * t.val)

private def jetExp (u : JetIndex) : Fin 5 →₀ ℕ :=
  Finsupp.single 1 u.2.2.val + Finsupp.single 2 u.2.1.val +
    Finsupp.single 3 (u.1.val - u.2.1.val)

private theorem jetExp_injective : Function.Injective jetExp := by
  rintro ⟨t, r, s⟩ ⟨t', r', s'⟩ h
  have hm := congrArg (fun e => e (1 : Fin 5)) h
  have hp := congrArg (fun e => e (2 : Fin 5)) h
  have hq := congrArg (fun e => e (3 : Fin 5)) h
  simp [jetExp] at hm hp hq
  have ht : t = t' := by omega
  subst t'
  rw [Fin.ext hm, Fin.ext hp]

private theorem jetIndex_card : Fintype.card JetIndex = 70 := by
  simp [JetIndex, Fintype.card_sigma, Fin.sum_univ_succ]

private theorem jetExp_mem (u : JetIndex) :
    monomial (jetExp u) 1 ∈ (slice 34).map strip := by
  have hj : Finsupp.weight jetWeight (jetExp u) ≤ 9 := by
    rw [jetWeight_eq]
    simp [jetExp]
    omega
  have hh : Finsupp.weight hWeight (jetExp u) = 0 := by
    simp only [jetExp, map_add, Finsupp.weight_single]
    simp [hWeight]
  have hw : Finsupp.weight weights (jetExp u) ≤ 34 := by
    rw [weights_eq, hh, show jetExp u 0 = 0 by simp [jetExp]]
    omega
  let i := 34 - Finsupp.weight weights (jetExp u)
  refine ⟨X 0 ^ i * monomial (jetExp u) 1, ⟨?_, ?_⟩, ?_⟩
  · have hx := ((isWeightedHomogeneous_X ℚ weights 0).pow i).mul
      (isWeightedHomogeneous_monomial weights (jetExp u) 1 rfl)
    simpa [show weights 0 = 1 from rfl, nsmul_eq_mul, i, Nat.sub_add_cancel hw] using hx
  · have hx := ((isWeightedHomogeneous_X ℚ hWeight 0).pow i).mul
      (isWeightedHomogeneous_monomial hWeight (jetExp u) 1 hh)
    simpa [show hWeight 0 = 0 from rfl] using hx
  · have he : jet (monomial (jetExp u) 1) = monomial (jetExp u) 1 := by
      ext e
      rw [jet_coeff]
      split
      · rfl
      · exact ((isWeightedHomogeneous_monomial jetWeight (jetExp u) _ rfl).coeff_eq_zero e
          (by omega)).symm
    rw [strip_X_mul]
    simp only [strip, LinearMap.comp_apply, he, AlgHom.toLinearMap_apply]
    rw [jetExp, monomial_add_single, monomial_add_single, ← X_pow_eq_monomial]
    simp

/-- Count all choices of `m,p,q` exponents with auxiliary weight below ten. -/
theorem strip_width : 70 ≤ Module.finrank ℚ ((slice 34).map strip) := by
  have hi := (basisMonomials (Fin 5) ℚ).linearIndependent.comp jetExp jetExp_injective
  rw [← jetIndex_card, ← finrank_span_eq_card hi]
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨u, rfl⟩
  exact jetExp_mem u

/-- All even weights from 14 through 34 contribute at least 30, since their
relations after projection embed into the rank-40 space at weight 34. -/
theorem high_lower (J : Ideal Poly) (hr : finrank ℚ ((rels (slice 34) J).map strip) ≤ 40)
    {k : ℕ} (hk : 14 ≤ k) (hle : k ≤ 34) : 30 ≤ hilbert (slice k) J := by
  have hw := strip_width.trans (Submodule.finrank_mono (strip_stable hk hle))
  have h : finrank ℚ ((rels (slice k) J).map strip) ≤ 40 :=
    (Submodule.finrank_mono (strip_relations_mono J hle)).trans hr
  have hl := projected_lower (slice k) J strip
  omega

/-! ## Bounds for the Hilbert functions -/

/-- If J is generated without H, its weight-2n quotient contains a copy of
all the four-variable quotients of even weights up to 2n. Coefficient
extraction recovers each component of the sum independently. -/
theorem sum_lower (J : Ideal Poly)
    (hc : ∀ f ∈ J, ∀ i, extract i f ∈ J) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), hilbert (slice (2 * i)) J ≤ hilbert (space (2 * n)) J := by
  let A := J.restrictScalars ℚ
  let B (i : Fin (n + 1)) := classes (slice (2 * i.val)) J
  let P : Poly →ₗ[ℚ] (Fin (n + 1) → Poly ⧸ A) :=
    LinearMap.pi fun i => A.mkQ.comp (extract (n - i.val))
  have ha : A ≤ LinearMap.ker P := by
    intro f hf
    apply LinearMap.mem_ker.mpr
    ext i
    exact (Submodule.Quotient.mk_eq_zero A).mpr (hc f hf _)
  let Q := A.liftQ P ha
  let e : (∀ i, B i) →ₗ[ℚ] (Fin (n + 1) → Poly ⧸ A) :=
    { toFun := fun x i => (x i).val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have he : Function.Injective e := by
    intro x y h
    exact funext fun i => Subtype.ext (congrFun h i)
  have hr : LinearMap.range e ≤ (classes (space (2 * n)) J).map Q := by
    rintro _ ⟨x, rfl⟩
    have hrep : ∀ i, ∃ p ∈ slice (2 * i.val), A.mkQ p = (x i).val := fun i => (x i).property
    choose p hp hq using hrep
    let f (i : Fin (n + 1)) := H ^ (n - i.val) * p i
    have hf (i : Fin (n + 1)) : f i ∈ space (2 * n) := by
      have hh : IsWeightedHomogeneous weights H 2 := isWeightedHomogeneous_X ℚ weights 4
      have hm := (hh.pow (n - i.val)).mul (hp i).1
      rw [nsmul_eq_mul, Nat.cast_id, show (n - i.val) * 2 + 2 * i.val = 2 * n by omega] at hm
      exact hm
    refine ⟨A.mkQ (∑ i, f i), ⟨_, Submodule.sum_mem _ (fun i _ => hf i), rfl⟩, ?_⟩
    change P (∑ i, f i) = _
    funext i
    change A.mkQ (extract (n - i.val) (∑ j, f j)) = (x i).val
    rw [map_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · unfold f
      rw [extract_H_mul (hp i).2, ite_eq_left rfl, hq]
    · intro j _ hji
      exact (extract_H_mul (hp j).2 (n - i.val) (n - j.val)).trans
        (ite_eq_right (by omega))
  have h := (Submodule.finrank_mono hr).trans (Submodule.finrank_map_le Q _)
  rw [LinearMap.finrank_range_of_inj he, finrank_pi_fintype] at h
  rw [← Fin.sum_univ_eq_sum_range]
  exact h

/-- First seven four-variable quotient dimensions, in the order 0,2,...,12. -/
def LowRanks (J : Ideal Poly) : Prop :=
  hilbert (slice 0) J = 1 ∧ hilbert (slice 2) J = 5 ∧ hilbert (slice 4) J = 13 ∧
  hilbert (slice 6) J = 24 ∧ hilbert (slice 8) J = 35 ∧ hilbert (slice 10) J = 42 ∧
  hilbert (slice 12) J = 41

theorem lower_from_slices (J : Ideal Poly) (hc : ∀ f ∈ J, ∀ i, extract i f ∈ J)
    (h₀ : LowRanks J) (r : ℕ)
    (h₁ : ∀ i, 7 ≤ i → i < 7 + r → 30 ≤ hilbert (slice (2 * i)) J) :
    161 + r * 30 ≤ hilbert (space (2 * (6 + r))) J := by
  apply le_trans _ (sum_lower J hc (6 + r))
  rw [show 6 + r + 1 = 7 + r by omega, Finset.sum_range_add]
  apply Nat.add_le_add
  · obtain ⟨h0, h2, h4, h6, h8, h10, h12⟩ := h₀
    norm_num [Finset.sum_range_succ, h0, h2, h4, h6, h8, h10, h12]
  · have hs : (∑ _i ∈ Finset.range r, 30 : ℕ) = r * 30 := by simp
    rw [← hs]
    apply Finset.sum_le_sum
    intro i hi
    exact h₁ _ (by omega) (by have := Finset.mem_range.mp hi; omega)

/-- Rank bounds can be supplied by an integral relation matrix with a modular
rank certificate. Only inclusion of the rows in the given relation space is needed. -/
theorem upper_from_matrix {m n : Type*} [Finite m] [Fintype n] (U : Submodule ℚ Poly)
    [FiniteDimensional ℚ U] (I : Ideal Poly) (M : Matrix m n ℤ)
    (coord : U ≃ₗ[ℚ] (n → ℚ))
    (hrows : ∀ i, (coord.symm ((M.map (Int.castRingHom ℚ)).row i) : Poly) ∈ I)
    (p : ℕ) [Fact p.Prime] :
    hilbert U I + (M.map (Int.castRingHom (ZMod p))).rank ≤ Fintype.card n := by
  let L : (n → ℚ) →ₗ[ℚ] Poly := U.subtype.comp coord.symm.toLinearMap
  let A := Submodule.span ℚ (Set.range (M.map (Int.castRingHom ℚ)).row)
  have hA : A.map L ≤ rels U I := by
    apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact ⟨(coord.symm _).property, hrows i⟩
  have hr := Submodule.finrank_mono hA
  have he := (Submodule.equivMapOfInjective L
    (U.subtype_injective.comp coord.symm.injective) A).finrank_eq
  rw [← he, show finrank ℚ A = _ from
    (M.map (Int.castRingHom ℚ)).finrank_span_range_row] at hr
  have hf := hilbert_add_rank U I
  rw [coord.finrank_eq, finrank_pi] at hf
  exact (Nat.add_le_add_left ((rank_mod_le_rank_rat M p).trans hr) _).trans hf.le

/-! ## Matching equations -/

/-- Even orders used after the degree-four normalization. -/
def orders (N : ℕ) : Set ℕ := {k | 6 ≤ k ∧ k ≤ N ∧ Even k}

/-- The coefficient multiplying S₄ in the equation of order k. -/
def target (k : ℕ) : ℚ := k * Pressure.coeff k / 12

/-- The traces S₆,...,Sₙ are parameters, with the fourth trace fixed above. -/
def equation (S : ℕ → Poly) (k : ℕ) : Poly :=
  S k - C (target k) * H ^ (k / 2 - 2) * S4

def matchingIdeal (N : ℕ) (S : ℕ → Poly) : Ideal Poly :=
  Ideal.span (equation S '' orders N)

/-- Adjoining S₄ removes every occurrence of H from the generators. -/
theorem enlarge_eq (N : ℕ) (S : ℕ → Poly) :
    enlarge (matchingIdeal N S) = Ideal.span (insert S4 (S '' orders N)) := by
  apply le_antisymm
  · have h4 : S4 ∈ Ideal.span (insert S4 (S '' orders N)) :=
      Ideal.subset_span (Set.mem_insert _ _)
    refine sup_le (Ideal.span_le.mpr ?_) ((Ideal.span_singleton_le_iff_mem _).mpr h4)
    rintro _ ⟨k, hk, rfl⟩
    exact Ideal.sub_mem _ (Ideal.subset_span (Set.mem_insert_of_mem _ ⟨k, hk, rfl⟩))
      (Ideal.mul_mem_left _ _ h4)
  · apply Ideal.span_le.mpr
    rintro _ (rfl | ⟨k, hk, rfl⟩)
    · exact S4_mem_enlarge _
    · have h : equation S k ∈ enlarge (matchingIdeal N S) :=
        le_enlarge _ (Ideal.subset_span ⟨k, hk, rfl⟩)
      have he := Ideal.add_mem _ h (Ideal.mul_mem_left _
        (C (target k) * H ^ (k / 2 - 2)) (S4_mem_enlarge _))
      simpa [equation] using he

theorem extract_mem_enlarge {N : ℕ} {S : ℕ → Poly}
    (hS : ∀ k ∈ orders N, S k ∈ slice k) :
    ∀ f ∈ enlarge (matchingIdeal N S), ∀ i, extract i f ∈ enlarge (matchingIdeal N S) := by
  rw [enlarge_eq]
  intro f hf i
  apply extract_mem _ hf i
  rintro _ (rfl | ⟨k, hk, rfl⟩)
  · exact S4_hfree
  · exact (hS k hk).2

/-- Each matching equation has the same weight as its normalized trace. -/
theorem equation_weight {S : ℕ → Poly} {N k : ℕ} (hk : k ∈ orders N)
    (hs : S k ∈ slice k) : equation S k ∈ space k := by
  have hh : IsWeightedHomogeneous weights H 2 := isWeightedHomogeneous_X ℚ weights 4
  have he := ((hh.pow (k / 2 - 2)).C_mul (target k)).mul S4_homogeneous
  obtain ⟨h6, _, t, ht⟩ := hk
  rw [nsmul_eq_mul, Nat.cast_id, show (k / 2 - 2) * 2 + 4 = k by omega] at he
  exact hs.1.sub he

/-! ## Interpreting the relation matrices -/

/-- The products of generators by complementary-weight monomials.
Taking w = hWeight restricts this to monomials independent of H.
Taking w = 0 allows all five variables. -/
def macaulayRows (s : Set Poly) (w : Fin 5 → ℕ) (n : ℕ) : Set Poly :=
  {p | ∃ f ∈ s, ∃ k ≤ n, f ∈ space k ∧ ∃ e : Fin 5 →₀ ℕ,
    Finsupp.weight weights e = n - k ∧ Finsupp.weight w e = 0 ∧ monomial e 1 * f = p}

/-- Homogeneous relation spaces are precisely the row spans, also when
a variable is omitted by requiring auxiliary weight zero. -/
theorem macaulay_span (s : Set Poly) (w : Fin 5 → ℕ) (n : ℕ)
    (hs : ∀ f ∈ s, ∃ k, f ∈ space k ∧ IsWeightedHomogeneous w f 0) :
    rels (space n ⊓ weightedHomogeneousSubmodule ℚ w 0) (Ideal.span s) =
      Submodule.span ℚ (macaulayRows s w n) := by
  apply le_antisymm
  · rintro p ⟨⟨hn, hw⟩, hp⟩
    let L := Submodule.span ℚ (macaulayRows s w n)
    let P := weightedHomogeneousComponent (R := ℚ) w 0
    let Q := weightedHomogeneousComponent (R := ℚ) weights n
    suffices h : ∀ g, P (Q (g * p)) ∈ L by
      simpa only [P, Q, one_mul, hn.weightedHomogeneousComponent_same,
        hw.weightedHomogeneousComponent_same] using h 1
    clear hn hw
    change p ∈ Submodule.span Poly s at hp
    induction hp using Submodule.span_induction with
    | zero => simp
    | add a b _ _ ha hb =>
      intro g
      rw [mul_add, map_add, map_add]
      exact L.add_mem (ha g) (hb g)
    | smul a b _ hb =>
      intro g
      rw [smul_eq_mul, ← mul_assoc]
      exact hb (g * a)
    | mem f hf =>
      intro g
      obtain ⟨k, hfk, hfw⟩ := hs f hf
      by_cases hk : k ≤ n
      case neg =>
        have hz : Q (g * f) = 0 := by
          let := weightedGradedAlgebra ℚ weights
          unfold Q
          rw [← weightedDecomposition.decompose'_apply]
          exact DirectSum.coe_decompose_mul_of_right_mem_of_not_le _ hfk hk
        rw [hz, map_zero]
        exact L.zero_mem
      unfold P Q
      rw [weightedHomogeneousComponent_mul_of_isWeightedHomogeneous_right hfk hk,
        weightedHomogeneousComponent_mul_of_isWeightedHomogeneous_right hfw le_rfl]
      let r := weightedHomogeneousComponent w 0
        (weightedHomogeneousComponent weights (n - k) g)
      change r * f ∈ L
      rw [r.as_sum, Finset.sum_mul]
      apply L.sum_mem
      intro e he
      have h₀ := mem_support_iff.mp he
      have hw' := weightedHomogeneousComponent_isWeightedHomogeneous (w := w) 0
        (weightedHomogeneousComponent weights (n - k) g) h₀
      have hk' : Finsupp.weight weights e = n - k := by
        apply weightedHomogeneousComponent_isWeightedHomogeneous (n - k) g
        simpa only [r, coeff_weightedHomogeneousComponent, hw', ite_true] using h₀
      have hrow : monomial e 1 * f ∈ L :=
        Submodule.subset_span ⟨f, hf, k, hk, hfk, e, hk', hw', rfl⟩
      simpa only [← smul_mul_assoc, smul_monomial, smul_eq_mul, mul_one] using
        L.smul_mem (r.coeff e) hrow
  · apply Submodule.span_le.mpr
    rintro _ ⟨f, hf, k, hk, hfk, e, he, hw, rfl⟩
    obtain ⟨_, _, hfw⟩ := hs f hf
    refine ⟨⟨?_, (isWeightedHomogeneous_monomial w e 1 hw).mul hfw⟩,
      Ideal.mul_mem_left _ _ (Ideal.subset_span hf)⟩
    have h := (isWeightedHomogeneous_monomial weights e 1 he).mul hfk
    rw [Nat.sub_add_cancel hk] at h
    exact h

theorem macaulay_space (s : Set Poly) (n : ℕ) (hs : ∀ f ∈ s, ∃ k, f ∈ space k) :
    rels (space n) (Ideal.span s) = Submodule.span ℚ (macaulayRows s 0 n) := by
  have hzero (p : Poly) : IsWeightedHomogeneous (0 : Fin 5 → ℕ) p 0 := by
    intro e _
    simp [Finsupp.weight_eq_sum]
  have he : space n = space n ⊓ weightedHomogeneousSubmodule ℚ (0 : Fin 5 → ℕ) 0 :=
    (inf_eq_left.mpr (fun p _ => hzero p)).symm
  rw [he]
  apply macaulay_span
  intro f hf
  obtain ⟨k, hk⟩ := hs f hf
  exact ⟨k, hk, hzero _⟩

theorem matching_rows {N n : ℕ} {S : ℕ → Poly}
    (hS : ∀ k ∈ orders N, S k ∈ slice k) :
    rels (space n) (matchingIdeal N S) =
      Submodule.span ℚ (macaulayRows (equation S '' orders N) 0 n) := by
  apply macaulay_space
  rintro _ ⟨k, hk, rfl⟩
  exact ⟨k, equation_weight hk (hS k hk)⟩

theorem enlarged_rows_full {N n : ℕ} {S : ℕ → Poly}
    (hS : ∀ k ∈ orders N, S k ∈ slice k) :
    rels (space n) (enlarge (matchingIdeal N S)) =
      Submodule.span ℚ (macaulayRows (insert S4 (equation S '' orders N)) 0 n) := by
  rw [enlarge, matchingIdeal, sup_comm, ← Ideal.span_insert]
  apply macaulay_space
  rintro _ (rfl | ⟨k, hk, rfl⟩)
  · exact ⟨4, S4_homogeneous⟩
  · exact ⟨k, equation_weight hk (hS k hk)⟩

theorem enlarged_rows {N n : ℕ} {S : ℕ → Poly}
    (hS : ∀ k ∈ orders N, S k ∈ slice k) :
    rels (slice n) (enlarge (matchingIdeal N S)) =
      Submodule.span ℚ (macaulayRows (insert S4 (S '' orders N)) hWeight n) := by
  rw [enlarge_eq]
  apply macaulay_span
  rintro _ (rfl | ⟨k, hk, rfl⟩)
  · exact ⟨4, S4_homogeneous, S4_hfree⟩
  · exact ⟨k, hS k hk⟩

/-! ## Specialization and the exclusion theorems -/

section Specialization

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- Normalized moment equations at a point with H = 1. -/
def Match (N : ℕ) (S : ℕ → Poly) (x : Fin 5 → K) (l : K) : Prop :=
  x 4 = 1 ∧ l * aeval x S4 = -1 ∧
    ∀ k ∈ orders N, l * aeval x (S k) = -algebraMap ℚ K (target k)

theorem vanish_ideal {N : ℕ} {S : ℕ → Poly} {x : Fin 5 → K} {l : K}
    (h : Match N S x l) : matchingIdeal N S ≤ RingHom.ker (aeval x) := by
  obtain ⟨hx, h4, hm⟩ := h
  have hl : l ≠ 0 := left_ne_zero_of_mul (by rw [h4]; exact neg_ne_zero.mpr one_ne_zero)
  apply Ideal.span_le.mpr
  rintro _ ⟨k, hk, rfl⟩
  apply RingHom.mem_ker.mpr
  rw [equation, map_sub, map_mul, map_mul, map_pow, H, aeval_X, hx, one_pow,
    mul_one, aeval_C, sub_eq_zero]
  apply mul_left_cancel₀ hl
  rw [hm k hk, mul_left_comm, h4, mul_neg_one]

/-- At H=1 the ideal membership certificate forces S₄=0, contrary to
the normalized degree-four equation. -/
theorem no_match_of_power {N : ℕ} {S : ℕ → Poly} {e : ℕ}
    (hm : H ^ 11 * S4 ^ e ∈ matchingIdeal N S) (x : Fin 5 → K) (l : K) :
    ¬ Match N S x l := by
  intro h
  have hz := RingHom.mem_ker.mp (vanish_ideal h hm)
  rw [map_mul, map_pow, H, aeval_X, h.1, one_pow, one_mul, map_pow] at hz
  have hn : l * aeval x S4 ≠ 0 := by rw [h.2.1]; exact neg_ne_zero.mpr one_ne_zero
  exact pow_ne_zero _ (right_ne_zero_of_mul hn) hz

/-- The 4823-by-4200 integer matrix in the degree-16 certificate. -/
theorem upper16_from_matrix (I : Ideal Poly) (M : Matrix (Fin 4823) (Fin 4200) ℤ)
    (coord : space 26 ≃ₗ[ℚ] (Fin 4200 → ℚ))
    (hrows : ∀ i, (coord.symm ((M.map (Int.castRingHom ℚ)).row i) : Poly) ∈ I)
    (hr : 3829 ≤ (M.map (Int.castRingHom (ZMod 101))).rank) :
    hilbert (space 26) I ≤ 371 := by
  have : Fact (Nat.Prime 101) := ⟨by norm_num⟩
  have h := upper_from_matrix (space 26) I M coord hrows 101
  rw [Fintype.card_fin] at h
  omega

/-- Input data for the order-16 calculation. The upper bound may be supplied
by `upper16_from_matrix`. -/
structure Ranks16 (S : ℕ → Poly) : Prop where
  traces : ∀ k ∈ orders 16, S k ∈ slice k
  upper : hilbert (space 26) (matchingIdeal 16 S) ≤ 371
  low : LowRanks (enlarge (matchingIdeal 16 S))
  high : ∀ i, 7 ≤ i → i < 14 → 30 ≤ hilbert (slice (2 * i)) (enlarge (matchingIdeal 16 S))

/-- Input data for the order-14 calculation. The upper bound is the result of
the modular spanning calculation at 31. The other ranks are rational. -/
structure Ranks14 (S : ℕ → Poly) : Prop where
  traces : ∀ k ∈ orders 14, S k ∈ slice k
  upper : hilbert (space 34) (matchingIdeal 14 S) ≤ 501
  low : LowRanks (enlarge (matchingIdeal 14 S))
  stripRank : finrank ℚ ((rels (slice 34) (enlarge (matchingIdeal 14 S))).map strip) ≤ 40
  jetI : finrank ℚ ((rels (space 34) (matchingIdeal 14 S)).map jet) = 530
  jetJ : finrank ℚ ((rels (space 34) (enlarge (matchingIdeal 14 S))).map jet) = 540

theorem Ranks16.lower {S : ℕ → Poly} (h : Ranks16 S) :
    371 ≤ hilbert (space 26) (enlarge (matchingIdeal 16 S)) :=
  lower_from_slices _ (extract_mem_enlarge h.traces) h.low 7 h.high

theorem Ranks14.lower {S : ℕ → Poly} (h : Ranks14 S) :
    491 ≤ hilbert (space 34) (enlarge (matchingIdeal 14 S)) :=
  lower_from_slices _ (extract_mem_enlarge h.traces) h.low 11
    (fun _ hi hj => high_lower _ h.stripRank (by omega) (by omega))

/-- The simpler exclusion through order 16. -/
theorem no_match16 {S : ℕ → Poly} (h : Ranks16 S) (x : Fin 5 → K) (l : K) :
    ¬ Match 16 S x l := by
  apply no_match_of_power (e := 1)
  rw [pow_one]
  exact order16_mem _ h.upper h.lower

/-- The sharper exclusion through order 14. -/
theorem no_match14 {S : ℕ → Poly} (h : Ranks14 S) (x : Fin 5 → K) (l : K) :
    ¬ Match 14 S x l :=
  no_match_of_power (order14_mem _ h.upper h.lower h.jetI h.jetJ) x l

/-- The interface between the polynomial certificate and Laurent trace moments. -/
structure Realizes (T : Walk.Blocks K) (N : ℕ) (S : ℕ → Poly) (x : Fin 5 → K) : Prop where
  hOne : x 4 = 1
  fourth : Walk.moment T 4 = 12 * aeval x S4
  higher : ∀ k ∈ orders N, Walk.moment T k = 12 * aeval x (S k)

theorem match_of_walk {T : Walk.Blocks K} {N : ℕ} {S : ℕ → Poly} {x : Fin 5 → K} {l : K}
    (hr : Realizes T N S x) (hm : Walk.Matches Pressure.coeff l T) : Match N S x l := by
  have calc_target (k : ℕ) (hk : 0 < k) (v : K) (hv : Walk.moment T k = 12 * v) :
      l * v = -algebraMap ℚ K (target k) := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    have he := hm n
    rw [hv] at he
    have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
    rw [target, Nat.cast_succ, map_div₀, map_ofNat, ← he]
    field_simp
  refine ⟨hr.hOne, ?_, fun k hk => calc_target k (by have := hk.1; omega) _ (hr.higher k hk)⟩
  have h4 := calc_target 4 (by decide) _ hr.fourth
  norm_num [target, Pressure.coeff_four] at h4
  exact h4

theorem no_walk16 {T : Walk.Blocks K} {S : ℕ → Poly} {x : Fin 5 → K}
    (h : Ranks16 S) (hr : Realizes T 16 S x) (l : K) :
    ¬ Walk.Matches Pressure.coeff l T :=
  fun hm => no_match16 h x l (match_of_walk hr hm)

theorem no_walk14 {T : Walk.Blocks K} {S : ℕ → Poly} {x : Fin 5 → K}
    (h : Ranks14 S) (hr : Realizes T 14 S x) (l : K) :
    ¬ Walk.Matches Pressure.coeff l T :=
  fun hm => no_match14 h x l (match_of_walk hr hm)

end Specialization

end Turns.SpinRank
