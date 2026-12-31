import Turns.Walk
import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Coordinates at a first pole

We work in an algebraically closed ultrametric field, so adjoining roots
does not change the ambient space. The hypotheses involve only the nine
invariants of the three blocks. We diagonalize A - C with the unit
eigenvalue first. A second basis change shrinks both off-diagonal entries
of B and C at once.
-/

noncomputable section
namespace Turns.Reversal.FirstCoord
open Matrix Walk IsUltrametricDist

variable {F : Type*} [NormedField F] [IsUltrametricDist F]

private theorem add_small {x y : F} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) : ‖x+y‖ < 1 :=
  (norm_add_le_max _ _).trans_lt (max_lt hx hy)

private theorem sub_small {x y : F} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) : ‖x-y‖ < 1 := by
  rw [sub_eq_add_neg]
  exact add_small hx (by rwa [norm_neg])

omit [IsUltrametricDist F] in
private theorem mul_small {x y : F} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ < 1) : ‖x*y‖ < 1 := by
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_right hx (norm_nonneg _)).trans_lt (by rwa [one_mul])

private theorem sub_norm_one {x y : F} (hx : ‖x‖ = 1) (hy : ‖y‖ < 1) : ‖x-y‖ = 1 := by
  rw [sub_eq_add_neg, norm_add_eq_max_of_norm_ne_norm (by rw [norm_neg,hx]; exact hy.ne'),
    norm_neg,hx,max_eq_left hy.le]

private theorem pair_small {x y : F} (h : ‖x+y‖ < 1) (h' : ‖x*y‖ < 1) :
    ‖x‖ < 1 ∧ ‖y‖ < 1 := by
  by_cases he : ‖x‖ = ‖y‖
  · rw [norm_mul, he, ← sq] at h'
    rw [he]
    exact ⟨(pow_lt_one_iff_of_nonneg (norm_nonneg y) (by decide : 2 ≠ 0)).mp h',
      (pow_lt_one_iff_of_nonneg (norm_nonneg y) (by decide : 2 ≠ 0)).mp h'⟩
  rw [norm_add_eq_max_of_norm_ne_norm he] at h
  exact max_lt_iff.mp h

private theorem pair_distinct {x y : F} (h : ‖x+y‖ = 1) (h' : ‖x*y‖ < 1) :
    (‖x‖ = 1 ∧ ‖y‖ < 1) ∨ (‖y‖ = 1 ∧ ‖x‖ < 1) := by
  rcases lt_trichotomy ‖x‖ ‖y‖ with ht | ht | ht
  · rw [norm_add_eq_max_of_norm_ne_norm ht.ne, max_eq_right ht.le] at h
    exact .inr ⟨h, ht.trans_eq h⟩
  · rw [norm_mul, ht, ← sq] at h'
    have hs := (pow_lt_one_iff_of_nonneg (norm_nonneg y) (by decide : 2 ≠ 0)).mp h'
    exact absurd h (add_small (ht.trans_lt hs) hs).ne
  · rw [norm_add_eq_max_of_norm_ne_norm ht.ne', max_eq_left ht.le] at h
    exact .inl ⟨h, ht.trans_eq h⟩

private def D (u v : F) : Mat F := !![u,0;0,v]

omit [IsUltrametricDist F] in
/-- Construct eigenvectors directly, allowing either or both off-diagonal entries to vanish. -/
private theorem eigenbasis (X : Mat F) (u v : F) (huv : u ≠ v)
    (ht : X.trace = u + v) (hd : X.det = u*v) :
    ∃ P : (Mat F)ˣ, (P : Mat F) * X * ↑P⁻¹ = D u v := by
  have lift (M : Mat F) (hM : M.det ≠ 0) (h : X * M = M * D u v) :
      ∃ P : (Mat F)ˣ, (P : Mat F) * X * ↑P⁻¹ = D u v := by
    let Q : (Mat F)ˣ := GeneralLinearGroup.mkOfDetNeZero M hM
    refine ⟨Q⁻¹, ?_⟩
    rw [inv_inv, Matrix.mul_assoc, show X * (Q : Mat F) = ↑Q * D u v from h,
      Units.inv_mul_cancel_left]
  rw [trace_fin_two] at ht
  rw [det_fin_two] at hd
  by_cases hb : X 0 1 = 0
  · by_cases hc : X 1 0 = 0
    · have hf : (X 0 0 - u)*(X 0 0 - v) = 0 := by
        rw [hb,zero_mul,sub_zero] at hd
        linear_combination X 0 0 * ht - hd
      rcases mul_eq_zero.mp hf with h | h
      · have hxu := sub_eq_zero.mp h
        have hxv : X 1 1 = v := by linear_combination ht - hxu
        refine ⟨1, ?_⟩
        ext i j
        fin_cases i <;> fin_cases j <;> simp [D,hb,hc,hxu,hxv]
      · have hxv := sub_eq_zero.mp h
        have hxu : X 1 1 = u := by linear_combination ht - hxv
        apply lift !![0,1;1,0] (by simp [det_fin_two])
        ext i j
        fin_cases i <;> fin_cases j <;> simp [D,Matrix.mul_apply,Fin.sum_univ_two,hb,hc,hxu,hxv]
    apply lift !![u-X 1 1,v-X 1 1; X 1 0, X 1 0]
    · simp [det_fin_two, ← sub_mul, sub_ne_zero.mpr huv, hc]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [D,Matrix.mul_apply,Fin.sum_univ_two]
      · linear_combination u * ht - hd
      · linear_combination v * ht - hd
      · ring
      · ring
  apply lift !![X 0 1,X 0 1;u-X 0 0,v-X 0 0]
  · simp [det_fin_two, ← mul_sub, sub_ne_zero.mpr huv.symm, hb]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [D,Matrix.mul_apply,Fin.sum_univ_two]
    · ring
    · ring
    · linear_combination u * ht - hd
    · linear_combination v * ht - hd

private theorem unit_eigenbasis [CharZero F] [IsAlgClosed F] (X : Mat F)
    (ht : ‖X.trace‖ = 1) (hd : ‖X.det‖ < 1) :
    ∃ (u v : F) (P : (Mat F)ˣ), ‖u‖ = 1 ∧ ‖v‖ < 1 ∧ (P : Mat F) * X * ↑P⁻¹ = D u v := by
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (X.trace ^ 2 - 4 * X.det) zero_lt_two
  let x := (X.trace + s)/2
  let y := (X.trace - s)/2
  have he : X.trace = x+y := by unfold x y; ring
  have hp : X.det = x*y := by unfold x y; linear_combination (1/4) * hs
  rw [he] at ht
  rw [hp] at hd
  rcases pair_distinct ht hd with ⟨hu,hv⟩ | ⟨hu,hv⟩
  · obtain ⟨P,hP⟩ := eigenbasis X x y (fun h => hv.ne' (hu.symm.trans (congrArg norm h))) he hp
    exact ⟨x,y,P,hu,hv,hP⟩
  · obtain ⟨P,hP⟩ := eigenbasis X y x (fun h => hv.ne' (hu.symm.trans (congrArg norm h)))
      (he.trans (add_comm x y)) (hp.trans (mul_comm x y))
    exact ⟨y,x,P,hu,hv,hP⟩

private theorem small_diagonal (X : Mat F) {u v : F} (hu : ‖u‖ = 1) (hv : ‖v‖ < 1)
    (hX : ‖X.trace‖ < 1) (hDX : ‖(D u v * X).trace‖ < 1) :
    ‖X 0 0‖ < 1 ∧ ‖X 1 1‖ < 1 := by
  have hsm := sub_small hDX (mul_small hv.le hX)
  have he : (D u v * X).trace - v * X.trace = (u-v)* X 0 0 := by
    simp only [trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
    simp [D]
    ring
  rw [he,norm_mul,sub_norm_one hu hv,one_mul] at hsm
  refine ⟨hsm, ?_⟩
  rw [trace_fin_two] at hX
  simpa using sub_small hX hsm

private theorem small_products (B C : Mat F) (hb : ‖B 0 0‖ < 1 ∧ ‖B 1 1‖ < 1)
    (hc : ‖C 0 0‖ < 1 ∧ ‖C 1 1‖ < 1)
    (hd : ‖B.det‖ < 1) (he : ‖C.det‖ < 1) (hi : ‖(B*C).trace‖ < 1) :
    ‖B 0 1 * B 1 0‖ < 1 ∧ ‖C 0 1 * C 1 0‖ < 1 ∧
      ‖B 0 1 * C 1 0‖ < 1 ∧ ‖C 0 1 * B 1 0‖ < 1 := by
  rw [det_fin_two] at hd he
  have hbp : ‖B 0 1 * B 1 0‖ < 1 := by simpa using sub_small (mul_small hb.1.le hb.2) hd
  have hcp : ‖C 0 1 * C 1 0‖ < 1 := by simpa using sub_small (mul_small hc.1.le hc.2) he
  refine ⟨hbp,hcp,pair_small ?_ ?_⟩
  · have hdiag := add_small (mul_small hb.1.le hc.1) (mul_small hb.2.le hc.2)
    have heq : B 0 1 * C 1 0 + C 0 1 * B 1 0 =
        (B*C).trace - (B 0 0 * C 0 0 + B 1 1 * C 1 1) := by
      simp [trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
      ring
    rw [heq]
    exact sub_small hi hdiag
  · rw [show B 0 1 * C 1 0 * (C 0 1 * B 1 0) =
        B 0 1 * B 1 0 * (C 0 1 * C 1 0) by ring]
    exact mul_small hbp.le hcp

omit [IsUltrametricDist F] in
private theorem rescale [CharZero F] [IsAlgClosed F] {x y : F} (h₃ : ‖(3:F)‖ < 1)
    (hxy : ‖x‖ * ‖y‖ < 1) :
    ∃ θ : F, θ ≠ 0 ∧ ‖θ‖ * ‖x‖ < 1 ∧ ‖θ‖⁻¹ * ‖y‖ < 1 := by
  have h3 : (3:F) ≠ 0 := by norm_num
  by_cases hx : x = 0
  · subst x
    by_cases hy : y = 0
    · exact ⟨1, one_ne_zero, by simp [hy]⟩
    refine ⟨y / 3, div_ne_zero hy h3, by simp, ?_⟩
    rw [norm_div, inv_div, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hy)]
    exact h₃
  by_cases hy : y = 0
  · subst y
    refine ⟨3 / x, div_ne_zero h3 hx, ?_, by simp⟩
    rwa [norm_div, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hx)]
  obtain ⟨θ,hθ⟩ := IsAlgClosed.exists_pow_nat_eq (y / x) zero_lt_two
  have hθ0 : θ ≠ 0 := fun h => div_ne_zero hy hx (hθ.symm.trans (by simp [h]))
  refine ⟨θ,hθ0, ?_, ?_⟩
  · apply (pow_lt_one_iff_of_nonneg (mul_nonneg (norm_nonneg θ) (norm_nonneg x))
        (by decide : 2 ≠ 0)).mp
    rwa [mul_pow, ← norm_pow,hθ,norm_div,sq, ←mul_assoc,
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hx), mul_comm]
  · apply (pow_lt_one_iff_of_nonneg
        (mul_nonneg (inv_nonneg.mpr (norm_nonneg θ)) (norm_nonneg y))
        (by decide : 2 ≠ 0)).mp
    rwa [mul_pow, inv_pow, ← norm_pow,hθ,norm_div,inv_div,sq, ←mul_assoc,
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hy)]

omit [IsUltrametricDist F] in
private theorem max_pair (b c : F) : ∃ x : F, ‖x‖ = max ‖b‖ ‖c‖ := by
  rcases le_total ‖b‖ ‖c‖ with h | h
  · exact ⟨c,(max_eq_right h).symm⟩
  · exact ⟨b,(max_eq_left h).symm⟩

omit [IsUltrametricDist F] in
private theorem rescale_both [CharZero F] [IsAlgClosed F] (B C : Mat F) (h₃ : ‖(3:F)‖ < 1)
    (hp : ‖B 0 1 * B 1 0‖ < 1 ∧ ‖C 0 1 * C 1 0‖ < 1 ∧
      ‖B 0 1 * C 1 0‖ < 1 ∧ ‖C 0 1 * B 1 0‖ < 1) :
    ∃ θ : F, θ ≠ 0 ∧ (‖θ‖ * ‖B 0 1‖ < 1 ∧ ‖θ‖⁻¹ * ‖B 1 0‖ < 1) ∧
      (‖θ‖ * ‖C 0 1‖ < 1 ∧ ‖θ‖⁻¹ * ‖C 1 0‖ < 1) := by
  obtain ⟨x,hx⟩ := max_pair (B 0 1) (C 0 1)
  obtain ⟨y,hy⟩ := max_pair (B 1 0) (C 1 0)
  simp only [norm_mul] at hp
  have hxy : ‖x‖ * ‖y‖ < 1 := by
    rw [hx,hy]
    rcases le_total ‖B 0 1‖ ‖C 0 1‖ with h | h <;>
      rcases le_total ‖B 1 0‖ ‖C 1 0‖ with g | g <;>
      simp only [max_eq_right h, max_eq_left h, max_eq_right g, max_eq_left g] <;>
      tauto
  obtain ⟨θ,hθ,hu,hl⟩ := rescale h₃ hxy
  rw [hx] at hu
  rw [hy] at hl
  have ht := norm_nonneg θ
  have hti := inv_nonneg.mpr ht
  exact ⟨θ,hθ,
    ⟨(mul_le_mul_of_nonneg_left (le_max_left _ _) ht).trans_lt hu,
     (mul_le_mul_of_nonneg_left (le_max_left _ _) hti).trans_lt hl⟩,
    ⟨(mul_le_mul_of_nonneg_left (le_max_right _ _) ht).trans_lt hu,
     (mul_le_mul_of_nonneg_left (le_max_right _ _) hti).trans_lt hl⟩⟩

private def change (P : (Mat F)ˣ) (M : Mat F) : Mat F := (P : Mat F) * M * ↑P⁻¹

omit [IsUltrametricDist F] in
private theorem change_mul (P : (Mat F)ˣ) (M N : Mat F) :
    change P (M*N) = change P M * change P N := by
  simp only [change, mul_assoc, Units.inv_mul_cancel_left]

omit [IsUltrametricDist F] in
private theorem change_comp (P Q : (Mat F)ˣ) (M : Mat F) :
    change (Q * P) M = change Q (change P M) := by
  simp only [change,_root_.mul_inv_rev,Units.val_mul, mul_assoc]

private def scale (θ : F) (ht : θ ≠ 0) : (Mat F)ˣ where
  val := D θ 1
  inv := D θ⁻¹ 1
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D,Matrix.mul_apply,Fin.sum_univ_two,ht]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D,Matrix.mul_apply,Fin.sum_univ_two,ht]

omit [IsUltrametricDist F] in
private theorem change_scale {θ : F} (ht : θ ≠ 0) (M : Mat F) :
    change (scale θ ht) M = !![M 0 0,θ * M 0 1;θ⁻¹ * M 1 0,M 1 1] := by
  change D θ 1 * M * D θ⁻¹ 1 = _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two] <;> simp [D, mul_comm, mul_left_comm, ht]

omit [IsUltrametricDist F] in
private theorem change_scale_small {θ : F} (ht : θ ≠ 0) (M : Mat F)
    (hd : ‖M 0 0‖ < 1 ∧ ‖M 1 1‖ < 1)
    (ho : ‖θ‖ * ‖M 0 1‖ < 1 ∧ ‖θ‖⁻¹ * ‖M 1 0‖ < 1) :
    ∀ i j, ‖change (scale θ ht) M i j‖ < 1 := by
  rw [change_scale]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [norm_mul,norm_inv,hd.1,hd.2,ho.1,ho.2]

/-- Divide all entries by the unit eigenvalue and conjugate by the same matrix. -/
def normalize (u : F) (P : (Mat F)ˣ) (M : Mat F) : Mat F :=
  u⁻¹ • ((P : Mat F) * M * ↑P⁻¹)

omit [IsUltrametricDist F] in
theorem normalize_sub (u : F) (P : (Mat F)ˣ) (A C : Mat F) :
    normalize u P (A-C) = normalize u P A - normalize u P C := by
  rw [normalize,normalize,normalize,mul_sub,sub_mul,smul_sub]

private theorem small_invariants (A B C : Mat F) (ha : ‖A.trace‖ = 1)
    (hc : ‖C.trace‖ < 1) (hd : ‖A.det‖ < 1)
    (hf : ‖C.det‖ < 1) (hg : ‖(A*B).trace‖ < 1)
    (hh : ‖(A*C).trace‖ < 1) (hi : ‖(B*C).trace‖ < 1) :
    ‖(A-C).trace‖ = 1 ∧ ‖(A-C).det‖ < 1 ∧
    ‖((A-C)*B).trace‖ < 1 ∧ ‖((A-C)*C).trace‖ < 1 := by
  have hdet : (A-C).det = A.det + C.det - A.trace * C.trace + (A*C).trace := by
    simp [det_fin_two,trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
    ring
  have hcc : (C*C).trace = C.trace * C.trace - (C.det + C.det) := by
    simp [det_fin_two,trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
    ring
  rw [trace_sub,hdet,sub_mul,trace_sub,trace_mul_comm C B,sub_mul,trace_sub,hcc]
  exact ⟨sub_norm_one ha hc, add_small (sub_small (add_small hd hf) (mul_small ha.le hc)) hh,
    sub_small hg hi, sub_small hh (sub_small (mul_small hc.le hc) (add_small hf hf))⟩

/-- The normalized coordinates at the first pole, with no assumptions on
the sizes of individual entries before the basis change. -/
theorem first_normalize [CharZero F] [IsAlgClosed F] (A B C : Mat F)
    (h₃ : ‖(3:F)‖ < 1) (ha : ‖A.trace‖ = 1) (hb : ‖B.trace‖ < 1) (hc : ‖C.trace‖ < 1)
    (hd : ‖A.det‖ < 1) (he : ‖B.det‖ < 1) (hf : ‖C.det‖ < 1)
    (hg : ‖(A*B).trace‖ < 1) (hh : ‖(A*C).trace‖ < 1) (hi : ‖(B*C).trace‖ < 1) :
    ∃ (u δ : F) (P : (Mat F)ˣ), ‖u‖ = 1 ∧ ‖δ‖ < 1 ∧
      normalize u P (A-C) = !![1,0;0,δ] ∧
      ∀ i j, ‖normalize u P B i j‖ < 1 ∧ ‖normalize u P C i j‖ < 1 := by
  obtain ⟨ht,hK,hKB,hKC⟩ := small_invariants A B C ha hc hd hf hg hh hi
  obtain ⟨u,v,P,hu,hv,hP⟩ := unit_eigenbasis _ ht hK
  change change P (A-C) = D u v at hP
  have hB := small_diagonal (change P B) hu hv
    (by rwa [change,trace_units_conj])
    (by rwa [← hP, ← change_mul,change,trace_units_conj])
  have hC := small_diagonal (change P C) hu hv
    (by rwa [change,trace_units_conj])
    (by rwa [← hP, ← change_mul,change,trace_units_conj])
  have hp := small_products (change P B) (change P C) hB hC
    (by rwa [change,det_units_conj]) (by rwa [change,det_units_conj])
    (by rwa [← change_mul,change,trace_units_conj])
  obtain ⟨θ,hθ,hx,hy⟩ := rescale_both _ _ h₃ hp
  refine ⟨u,u⁻¹*v,scale θ hθ * P,hu, by rwa [norm_mul,norm_inv,hu,inv_one,one_mul],?_,?_⟩
  · change u⁻¹ • change (scale θ hθ * P) (A-C) = _
    rw [change_comp,hP,change_scale]
    have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (hu ▸ one_ne_zero)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D, hu0]
  · intro i j
    change ‖(u⁻¹ • change (scale θ hθ * P) B) i j‖ < 1 ∧
      ‖(u⁻¹ • change (scale θ hθ * P) C) i j‖ < 1
    simp only [change_comp,Matrix.smul_apply,smul_eq_mul,norm_mul,norm_inv,hu,inv_one,one_mul]
    exact ⟨change_scale_small hθ _ hB hx i j,change_scale_small hθ _ hC hy i j⟩

end Turns.Reversal.FirstCoord
