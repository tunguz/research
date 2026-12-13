import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Involution fusion in PSL₂

A noncentral lift X whose square is central has trace zero. In a basis
(v, Xv) it is the standard quarter-turn matrix W. We can arrange for the
change-of-basis matrix to have determinant one by multiplying it on the
right by a matrix uI + wW. Its determinant is u² + w², and every scalar
of a finite field is represented by this form, including in characteristic two.
-/

namespace Doro.Imported

open Matrix
open scoped MatrixGroups

variable {K : Type*} [Field K]

open Polynomial in
private theorem sum_two_squares [Finite K] (z : K) : ∃ u w : K, u ^ 2 + w ^ 2 = z := by
  by_cases h : ringChar K = 2
  · obtain ⟨u, hu⟩ := FiniteField.isSquare_of_char_two h z
    exact ⟨u, 0, by simp [pow_two, hu]⟩
  let _ := Fintype.ofFinite K
  simpa [sub_eq_zero, ← add_sub_assoc] using
    FiniteField.exists_root_sum_quadratic (degree_X_pow 2) (degree_X_pow_sub_C two_pos z)
      (FiniteField.odd_card_of_char_ne_two h)

private def W (K : Type*) [Field K] : SL(2, K) :=
  ⟨!![0, -1; 1, 0], by simp [det_fin_two]⟩

private theorem slTwo_conjugate [Finite K] (X : SL(2, K))
    (hn : X ∉ Subgroup.center SL(2, K)) (hs : X * X ∈ Subgroup.center SL(2, K)) :
    IsConj (W K) X := by
  let a := X.val 0 0
  let b := X.val 0 1
  let c := X.val 1 0
  let d := X.val 1 1
  have hX : X.val = !![a, b; c, d] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hdet : a * d - b * c = 1 := (det_fin_two X.val).symm.trans X.property
  have nonscalar : b = 0 → c = 0 → a = d → False := by
    intro hb hc had
    apply hn
    refine SpecialLinearGroup.mem_center_iff.mpr ⟨a, ?_, ?_⟩
    · simpa [hb, ← had, pow_two] using hdet
    · rw [hX, hb, hc, ← had]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [scalar_apply]
  obtain ⟨r, _, hr⟩ := SpecialLinearGroup.mem_center_iff.mp hs
  rw [SpecialLinearGroup.coe_mul, hX] at hr
  have h00 := congrArg (fun A : Matrix (Fin 2) (Fin 2) K => A 0 0) hr
  have h01 := congrArg (fun A : Matrix (Fin 2) (Fin 2) K => A 0 1) hr
  have h10 := congrArg (fun A : Matrix (Fin 2) (Fin 2) K => A 1 0) hr
  have h11 := congrArg (fun A : Matrix (Fin 2) (Fin 2) K => A 1 1) hr
  simp [scalar_apply, Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h10 h11
  have htr : a + d = 0 := by
    by_contra hne
    apply nonscalar
    · apply (mul_eq_zero.mp (show (a + d) * b = 0 by linear_combination -h01)).resolve_left hne
    · apply (mul_eq_zero.mp (show (a + d) * c = 0 by linear_combination -h10)).resolve_left hne
    · apply sub_eq_zero.mp
      apply (mul_eq_zero.mp (show (a + d) * (a - d) = 0 by
        linear_combination h11 - h00)).resolve_left hne
  obtain ⟨x, y, hxy⟩ : ∃ x y : K, x * (c * x + d * y) - y * (a * x + b * y) ≠ 0 := by
    by_cases hc : c = 0
    · by_cases hb : b = 0
      · exact ⟨1, 1, by simpa [hb, hc, sub_ne_zero] using Ne.symm (nonscalar hb hc)⟩
      · exact ⟨0, 1, by simp [hb]⟩
    · exact ⟨1, 0, by simp [hc]⟩
  let C : Matrix (Fin 2) (Fin 2) K := !![x, a*x+b*y; y, c*x+d*y]
  have hC : C.det ≠ 0 := by simpa [C, det_fin_two, mul_comm y] using hxy
  have hCW : C * (W K).val = X.val * C := by
    rw [hX]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [C, W, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination x * hdet - (a*x+b*y) * htr
    · linear_combination y * hdet - (c*x+d*y) * htr
  obtain ⟨u,w,huw⟩ := sum_two_squares C.det⁻¹
  let S : Matrix (Fin 2) (Fin 2) K := !![u, -w; w, u]
  have hS : S.det = C.det⁻¹ := by simpa [S, det_fin_two, pow_two] using huw
  have hSW : S * (W K).val = (W K).val * S := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [S, W, Matrix.mul_apply, Fin.sum_univ_two]
  let P : SL(2, K) := ⟨C * S, by rw [Matrix.det_mul, hS, mul_inv_cancel₀ hC]⟩
  refine isConj_iff.mpr ⟨P, mul_inv_eq_iff_eq_mul.mpr (Subtype.ext ?_)⟩
  change (C * S) * (W K).val = X.val * (C * S)
  rw [mul_assoc, hSW, ← mul_assoc, hCW, mul_assoc]

/-- All involutions of PSL₂ over a finite field are conjugate. -/
theorem pslTwo_involutions_conjugate [Finite K] (s t : PSL(2, K))
    (hs : orderOf s = 2) (ht : orderOf t = 2) : IsConj s t := by
  let π := QuotientGroup.mk' (Subgroup.center SL(2, K))
  have step (z : PSL(2, K)) (hz : orderOf z = 2) : IsConj (π (W K)) z := by
    obtain ⟨X, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center SL(2, K)) z
    apply π.map_isConj
    apply slTwo_conjugate
    · intro hc
      have he : π X = 1 := (QuotientGroup.eq_one_iff X).mpr hc
      exact (by decide : (1 : ℕ) ≠ 2) ((orderOf_eq_one_iff.mpr he).symm.trans hz)
    · apply (QuotientGroup.eq_one_iff _).mp
      change π (X * X) = 1
      rw [map_mul, ← pow_two]
      change orderOf (π X) = 2 at hz
      simpa only [hz] using pow_orderOf_eq_one (π X)
  exact (step s hs).symm.trans (step t ht)

end Doro.Imported
