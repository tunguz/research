import PerBase

/-!
# Thermodynamic limit from comparisons on multiples

The comparison on a common multiple makes the full sequence Cauchy.
At each fixed positive side, monotonicity along its dyadic covers
identifies the sign of the correction.
-/

namespace Ising3D.Per
open Filter Topology

private theorem dyadic_cofinal (n : ℕ) (hn : 0 < n) :
    Tendsto (fun k : ℕ => 2^k * n) atTop atTop :=
  tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_right (2^k) hn)
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ)))

theorem limit_of_multiples (f : ℕ → ℝ) (C : ℝ) (_hC : 0 ≤ C)
    (h : ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, 0 < m → n ∣ m → |f m - f n| ≤ C/(n:ℝ)^3)
    (hd : ∀ n : ℕ, 0 < n → f (2*n) ≤ f n) :
    ∃ p : ℝ, Tendsto f atTop (𝓝 p) ∧ (∀ n : ℕ, 0 < n → p ≤ f n) ∧
      ∀ᶠ n : ℕ in atTop, f n - p ≤ C/(n:ℝ)^3 := by
  have hz : Tendsto (fun n : ℕ => C/(n:ℝ)^3) atTop (𝓝 0) :=
    ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp tendsto_natCast_atTop_atTop).const_div_atTop C
  have hc : CauchySeq f := by
    refine Metric.cauchySeq_iff.mpr ?_
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((h.and (eventually_gt_atTop 0)).and (hz.eventually_lt_const (half_pos hε)))
    refine ⟨N, ?_⟩
    intro m hm n hn
    obtain ⟨⟨em, pm⟩, sm⟩ := hN m hm
    obtain ⟨⟨en, pn⟩, sn⟩ := hN n hn
    have hmn := Nat.mul_pos pm pn
    rw [Real.dist_eq]
    apply lt_of_le_of_lt (abs_sub_le _ (f (m*n)) _)
    rw [abs_sub_comm (f m)]
    exact (add_lt_add ((em _ hmn (Nat.dvd_mul_right m n)).trans_lt sm)
      ((en _ hmn (Nat.dvd_mul_left n m)).trans_lt sn)).trans_eq (add_halves ε)
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨p, hp, ?_, ?_⟩
  · intro n hn
    apply le_of_tendsto (hp.comp (dyadic_cofinal n hn))
    refine Eventually.of_forall fun k => ?_
    change f (2^k * n) ≤ f n
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_assoc]
      exact (hd _ (Nat.mul_pos (pow_pos (by decide) _) hn)).trans ih
  · filter_upwards [h, eventually_gt_atTop 0] with n he hn
    apply le_of_tendsto (tendsto_const_nhds.sub (hp.comp (dyadic_cofinal n hn)))
    refine Eventually.of_forall fun k => ?_
    exact (abs_sub_le_iff.mp (he (2^k*n) (Nat.mul_pos (pow_pos (by decide) _) hn)
      (Nat.dvd_mul_left n _))).2

end Ising3D.Per

#print axioms Ising3D.Per.limit_of_multiples
