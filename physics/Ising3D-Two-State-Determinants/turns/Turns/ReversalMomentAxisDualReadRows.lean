import Turns.ReversalMomentAxisDualReadJet

/-! # Even and odd rows of the first-order single-axis projection -/

noncomputable section
namespace Turns.ReversalMoment.Cone
open PowerSeries TrivSqZeroExt

variable {K : Type*} [Field K] [CharZero K]

private theorem rat_scalar (n : ℕ) :
    algebraMap ℚ (Inactive K) (1/((n:ℚ)+1)) = inactiveC K (1/((n:K)+1)) := by
  rw [← (inactiveC K).map_rat_algebraMap, map_div₀, map_one, map_add, map_natCast, map_one]

theorem singleRead_even (p e g b : K) (v : K⟦X⟧) (n : ℕ) {h : K} (hh : 2*h = 1) :
    -singleRead K (2*n)
      (-inl ((algebraMap ℚ (Inactive K) (1/((n:ℚ)+1))) * (rootA p e v)^(n+1)) -
        inr ((rootA p e v)^n * thirdB p e b)) =
      upperInt (rootA p e v) (cubicRow p e g b v) h (2*n) := by
  have hn : 2*n/2 = n := by omega
  have h₀ : 2*n%2 = 0 := by omega
  rw [upperInt,ite_eq_left h₀, hn, ← (single_row_terms K n hh).2,
    ← (single_row_terms K n hh).1, reflected_constant,cubicRow_one]
  rw [rat_scalar, singleRead_apply, hn]
  simp only [fst_sub, snd_sub, fst_neg, snd_neg, fst_inl, snd_inl, fst_inr, snd_inr,
    sub_zero, neg_zero, zero_sub, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply,
    map_neg, inactiveC_apply, AddMonoidAlgebra.coeff_single_zero_mul, coeff_C_mul,
    map_mul, constantCoeff_C]
  ring

omit [CharZero K] in
theorem singleRead_odd (p e g b : K) (v : K⟦X⟧) (n : ℕ) (h : K) :
    -singleRead K (2*n+1) (-inr ((rootA p e v)^n * thirdC p e g b v)) =
      upperInt (rootA p e v) (cubicRow p e g b v) h (2*n+1) := by
  have hn : (2*n+1)/2 = n := by omega
  have h₀ : (2*n+1)%2 ≠ 0 := by omega
  rw [upperInt,ite_eq_right h₀,hn,cubicRow_zero,cubicRow_two,singleRead_apply,hn]
  simp

/-- Both rows agree before reduction, even for indices divisible by three. -/
theorem dual_read (p e g b : K) (v : K⟦X⟧) (k : ℕ) :
    -singleRead K k
      (coeff (k+2) (dualLog (rootA p e v) (thirdB p e b) (thirdC p e g b v))) =
      upperCT p e v (cubicRow p e g b v) k := by
  have h₂ : (2:K) * (1/2) = 1 := by norm_num
  rw [upperCT, single_total _ _ _ h₂]
  obtain ⟨n,rfl|rfl⟩ : ∃ n, k = 2*n ∨ k = 2*n+1 := ⟨k/2,by omega⟩
  · rw [dual_even, singleRead_even _ _ _ _ _ _ h₂]
  · rw [show 2*n+1+2 = 2*n+3 by omega, dual_odd, singleRead_odd]

end Turns.ReversalMoment.Cone
