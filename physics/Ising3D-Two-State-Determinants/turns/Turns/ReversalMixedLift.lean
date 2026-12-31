import Turns.ReversalPolesCases
import Turns.ReversalMixedInitial

/-!
# The integral mixed parameter at three

The chosen root has reduction one. The separatedness argument uses only
the norm of three, with no discrete valuation or completeness assumption.
-/
noncomputable section
namespace Turns.ReversalMixed

open Reversal.Poles
variable {K : Type*} [NormedField K] [IsUltrametricDist K]

theorem integers_hausdorff (h₃ : ‖(3:K)‖ < 1) :
    IsHausdorff (Ideal.span {(3:integers K)}) (integers K) := by
  constructor
  intro x hx
  apply (integers K).subtype_injective
  rw [map_zero]
  by_contra h
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.mpr h) h₃
  have hm : x ∈ Ideal.span {(3:integers K)} ^ n := by
    simpa using SModEq.sub_mem.mp (hx n)
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hm
  obtain ⟨y, hy⟩ := hm
  apply hn.not_ge
  rw [hy, map_mul, map_pow, map_ofNat, norm_mul, norm_pow]
  exact mul_le_of_le_one_right (by positivity) y.property

variable [IsAlgClosed K] [CharP (ClosedResidue K) 3]

theorem exists_k (E : integers K) (he : residue E = 0) :
    ∃ u : integers K, residue u = 1 ∧ 2*E = u*(u-1) := by
  let a : integers K := 1 + 8*E
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (a : K) zero_lt_two
  have hsn : ‖s‖ ≤ 1 := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) zero_le_one
    rw [one_pow, ← norm_pow, hs]
    exact a.property
  let w : integers K := ⟨s,hsn⟩
  have hw : w^2 = a := Subtype.ext hs
  have hres : residue w ^ 2 = 1 ^ 2 := by
    rw [← map_pow, hw]
    simp [a,he]
  obtain ⟨t, ht, hsq⟩ : ∃ t : integers K, residue t = 1 ∧ t^2 = 1 + 8*E := by
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hres with h|h
    · exact ⟨w,h,hw⟩
    · exact ⟨-w, by rw [map_neg,h,neg_neg], by rw [neg_sq,hw]⟩
  have h2 : IsUnit (2 : integers K) := by
    apply (unit_iff_norm_one _).mpr
    exact norm_unit _ (by rw [map_ofNat]; exact unit_two)
  obtain ⟨v,hv⟩ := h2.exists_right_inv
  let u := v*(1+t)
  have hu : 2*u = 1+t := by rw [show u = _ from rfl, ← mul_assoc, hv, one_mul]
  refine ⟨u,?_,?_⟩
  · apply mul_left_cancel₀ (unit_two (k := ClosedResidue K))
    rw [← map_ofNat (residue (K := K)) 2, ← map_mul, hu, map_add, map_one, ht, map_ofNat]
    ring
  · apply (h2.pow 2).mul_left_cancel
    linear_combination -hsq - (2*u-1+t)*hu

end Turns.ReversalMixed

namespace Turns.ReversalMixed
open Reversal.Poles

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CharZero K]

omit [CharZero K] in
lemma fg_three (n : ℕ) : ((Ideal.span {(3:integers K)})^n).FG := by
  rw [Ideal.span_singleton_pow]
  exact Submodule.fg_span (Set.finite_singleton _)

lemma radical_three (n : ℕ) (x : integers K) (hx : residue x = 0) :
    x ∈ ((Ideal.span {(3:integers K)})^n).radical := by
  have h : (3:K)^n ≠ 0 := pow_ne_zero _ (by norm_num)
  obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.mpr h) ((valnorm_lt x).mp hx)
  have hv : ‖(x:K)^m/(3:K)^n‖ ≤ 1 := by
    rw [norm_div, norm_pow (x : K)]
    exact (div_le_one (norm_pos_iff.mpr h)).mpr hm.le
  rw [Ideal.span_singleton_pow]
  refine ⟨m,Ideal.mem_span_singleton.mpr ⟨⟨_,hv⟩,?_⟩⟩
  apply (integers K).subtype_injective
  rw [map_pow,map_mul,map_pow,map_ofNat]
  exact (mul_div_cancel₀ _ h).symm

end Turns.ReversalMixed
