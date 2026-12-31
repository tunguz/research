import Turns.ReversalDecayLog

/-!
# A single scalar clears the logarithm in every degree

The Euler derivative of a unit is integral in the same coefficient
subring, so at degree i it suffices to clear exactly the integer i.
For the small parameter c the tail of cⁱ/i already lies in the unit ball.
The factorial of the finite cutoff clears the remaining losses.
-/
noncomputable section
namespace Turns.Decay
open PowerSeries Filter Topology IsUltrametricDist

theorem coeff_quotient_mem {S : Type*} [CommRing S] (A : Subring S)
    {u v : S⟦X⟧} (hv : constantCoeff v = 1)
    (h₁ : ∀ n, coeff n v ∈ A) (h₂ : ∀ n, coeff n (u*v) ∈ A) (n : ℕ) :
    coeff n u ∈ A := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have he := h₂ n
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff i u * coeff j v), Finset.sum_range_succ, Nat.sub_self,
      coeff_zero_eq_constantCoeff_apply,hv,mul_one] at he
    have ht : ∑ i ∈ Finset.range n, coeff i u * coeff (n-i) v ∈ A :=
      A.sum_mem fun i hi => A.mul_mem (ih i (Finset.mem_range.mp hi)) (h₁ _)
    simpa using A.sub_mem he ht

theorem coeff_log_mem {S : Type*} [CommRing S] [Algebra ℚ S] (A : Subring S)
    {Z : S⟦X⟧} (h₀ : constantCoeff Z = 1) (hZ : ∀ n, coeff n Z ∈ A) (n : ℕ) :
    (n:S) * coeff n (logOf Z) ∈ A := by
  cases n with
  | zero => simp
  | succ n =>
    rw [mul_comm,Nat.cast_succ,← coeff_derivative]
    apply coeff_quotient_mem A h₀ hZ
    rw [Axis.derivative_logOf_mul_self _ h₀]
    intro m
    rw [coeff_derivative]
    exact A.mul_mem (hZ _) (A.add_mem (natCast_mem A _) A.one_mem)

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CharZero K]

theorem log_clear {c : K} (hc : ‖c‖ < 1) (h₃ : ‖(3:K)‖ < 1) :
    ∃ D : K, D ≠ 0 ∧ ‖D‖ ≤ 1 ∧ ∀ i : ℕ, ‖D * c^i / i‖ ≤ 1 := by
  obtain ⟨N,hN⟩ := paid_denominator h₃ (norm_nonneg c) hc 0
  refine ⟨N.factorial,Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _),norm_natCast_le_one K _,?_⟩
  intro i
  by_cases hi : i = 0
  · simp [hi]
  have hin : (i : K) ≠ 0 := Nat.cast_ne_zero.mpr hi
  rcases le_total i N with h|h
  · obtain ⟨a,ha⟩ := Nat.dvd_factorial (Nat.pos_of_ne_zero hi) h
    rw [ha,Nat.cast_mul,mul_assoc,mul_div_cancel_left₀ _ hin,norm_mul,norm_pow]
    exact (mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) (norm_natCast_le_one K _)).trans
      (pow_le_one₀ (norm_nonneg _) hc.le)
  have h' := hN i h i (Nat.pos_of_ne_zero hi) le_rfl
  rw [pow_zero,one_mul,norm_mul] at h'
  rw [norm_div,div_le_one (norm_pos_iff.mpr hin),norm_mul,norm_pow]
  exact (mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) (norm_natCast_le_one K _)).trans
    (h'.trans (mul_le_of_le_one_left (norm_nonneg _) h₃.le))

namespace PoleGroup

variable {R : Type*} [CommRing R] [Nontrivial R]
    (G : PoleGroup R) (φ : R →+* K) {Z : R⟦X⟧⟦X⟧}

omit [IsUltrametricDist K] in
theorem log_lift (h₀ : constantCoeff Z = 1)
    (hZ : ∀ i, coeff (i+1) Z ∈ G.split.ambient) (i : ℕ) :
    ∃ u ∈ G.split.ambient, PowerSeries.map φ u =
      (i : K⟦X⟧) * coeff i (logOf (PowerSeries.map (PowerSeries.map φ) Z)) := by
  have h := coeff_log_mem (G.split.ambient.map (PowerSeries.map φ))
    (Z := PowerSeries.map (PowerSeries.map φ) Z)
    (by rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,h₀,map_one])
  apply h _ i
  intro n
  rw [coeff_map]
  refine ⟨_,?_,rfl⟩
  cases n with
  | zero => rw [coeff_zero_eq_constantCoeff_apply,h₀]; exact G.split.ambient.one_mem
  | succ n => exact hZ n

variable (hφ : ∀ x, ‖φ x‖ ≤ 1) (hr : ∀ x : K, ‖x‖ ≤ 1 → x ∈ φ.range)
  {c : K} (hc : ‖c‖ < 1) (h₃ : ‖(3:K)‖ < 1)

include hφ hr hc h₃

/-- One scalar, independent of the parameter order and Taylor coefficient.
The lifted terms are rational in the original localization. -/
theorem cleared_log (h₀ : constantCoeff Z = 1)
    (hZ : ∀ i, coeff (i+1) Z ∈ G.split.ambient) :
    ∃ D : K, D ≠ 0 ∧ ∃ z : ℕ → R⟦X⟧,
      (∀ i, z i ∈ G.split.ambient) ∧
      (∀ i, PowerSeries.map φ (z i) =
        (D * c^i) • coeff i (logOf (PowerSeries.map (PowerSeries.map φ) Z))) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ i in cofinite, ∀ n, ‖φ (coeff n (z i))‖ < ε) := by
  obtain ⟨D,hD,hb,hc'⟩ := log_clear hc h₃
  choose b he using fun i : ℕ => (show ∃ b, φ b = D * c^i / i from hr _ (hc' i))
  choose u hu hv using G.log_lift φ h₀ hZ
  refine ⟨D,hD,fun i => C (b i) * u i,?_,?_,?_⟩
  · intro i
    apply G.split.ambient.mul_mem _ (hu i)
    rw [← Polynomial.coe_C]
    exact G.split.rmem (G.right_iff.mpr ⟨1,G.away.one_mem,Regular.polynomial _⟩)
  · intro i
    rw [map_mul,map_C,he,hv,PowerSeries.smul_eq_C_mul,← mul_assoc,
      ← map_natCast (C : K →+* K⟦X⟧),← map_mul]
    by_cases hi : i = 0
    · have hc₀ : constantCoeff (PowerSeries.map (PowerSeries.map φ) Z) = 1 := by
        rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
          h₀, map_one]
      rw [hi,coeff_zero_eq_constantCoeff_apply,constantCoeff_logOf hc₀,mul_zero,mul_zero]
    · rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hi)]
  · apply uniform_log_bound h₃ (norm_nonneg c) hc (m := fun i : ℕ => i)
      (by rw [Nat.cofinite_eq_atTop]; exact tendsto_id)
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_gt_atTop 0] with i hi
    intro n
    refine ⟨i,hi,le_rfl,?_⟩
    rw [coeff_C_mul,map_mul,he,← mul_assoc, mul_assoc (3 : K) (i : K),
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hi.ne'),norm_mul,norm_mul,norm_mul,norm_pow]
    have hp : 0 ≤ ‖D‖ * ‖c‖^i := mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)
    exact (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) hp) (hφ _)).trans
      ((mul_le_of_le_one_left hp h₃.le).trans
        (mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) hb))

end PoleGroup
end Turns.Decay
