import Turns.RationalScale
import Turns.LogDet
import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Decay at a pole for the projected logarithmic derivatives

With X = t² and τ = 1 − X, define Φ up to an additive constant by
−3 Φ = CT log det(I − t D T). Scaling every block by s multiplies the
trace of length k by s^k. A pressure match then gives the coefficients of
X ∂X Φ with no denominator depending on k. Decay is uniform even if the
normalized multiplier has a pole, since the multiplier stays fixed.
-/

noncomputable section
namespace Turns.Precision

open Filter Topology Walk PowerSeries

section Norm
variable {F : Type*} [NormedField F]

/-- Normalized pressure at order 2n, in the convention of cyclic §2.
The value is the degree n coefficient of X ∂X Φ for a matched walk. -/
def D (s μ : F) (n : ℕ) : F := (-2 / μ) * (Pressure.z (2*n) : F) * s ^ (2*n)

variable [IsUltrametricDist F] {s : F}

theorem D_bound (s μ : F) (n : ℕ) :
    ‖D s μ n‖ ≤ ‖-2 / μ‖ * ‖s‖ ^ (2*n) := by
  rw [D, norm_mul, norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one _ _))
    (pow_nonneg (norm_nonneg _) _)

theorem D_decay (hs : ‖s‖ < 1) (μ : F) : Tendsto (D s μ) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun n => by simp only [id]; omega) tendsto_id
  have hlim : Tendsto (fun n : ℕ => ‖-2 / μ‖ * ‖s‖ ^ (2*n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hs).comp h).const_mul ‖-2 / μ‖
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_const_nhds.squeeze hlim (fun _ => norm_nonneg _) (D_bound s μ))

/-- Coefficients of τ ∂τ Φ = (X − 1) ∂X Φ. -/
theorem tau_decay (hs : ‖s‖ < 1) (μ : F) :
    Tendsto (fun n => D s μ n - D s μ (n+1)) atTop (𝓝 0) := by
  have h := D_decay hs μ
  simpa only [Function.comp_def, sub_zero] using h.sub (h.comp (tendsto_add_atTop_nat 1))

/-- At t-degree 2n the logarithmic derivative t ∂t has an extra factor two. -/
theorem double_decay (hs : ‖s‖ < 1) (μ : F) :
    Tendsto (fun n => 2 * D s μ n) atTop (𝓝 0) := by
  simpa only [mul_zero] using (D_decay hs μ).const_mul 2

theorem double_tau_decay (hs : ‖s‖ < 1) (μ : F) :
    Tendsto (fun n => 2 * D s μ n - 2 * D s μ (n+1)) atTop (𝓝 0) := by
  simpa only [mul_zero, mul_sub] using (tau_decay hs μ).const_mul 2

end Norm

section Series
variable {F : Type*} [NormedField F] [CharZero F]
variable {μ : F} {T : Blocks F}

theorem match_moment (h : Matches Pressure.coeff μ T) {k : ℕ} (hk : 0 < k) :
    -μ * moment T k = 12 * (Pressure.z k : F) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [h n, ← Nat.cast_succ, ← Pressure.V_cast, map_intCast, Pressure.V,
    Int.cast_mul, Int.cast_ofNat]

theorem match_ne_zero (h : Matches Pressure.coeff μ T) : μ ≠ 0 := by
  have hm := h 3
  intro hμ
  norm_num [hμ, Pressure.coeff_four] at hm

theorem D_pressure (s μ : F) (n : ℕ) :
    D s μ n = -(n : F) / (3 * μ) * (algebraMap ℚ F (Pressure.coeff (2*n))) * s ^ (2*n) := by
  rw [D, ← map_intCast (algebraMap ℚ F), Pressure.z_cast, map_div₀, map_mul, map_natCast,
    Nat.cast_mul, Nat.cast_ofNat, map_ofNat]
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  ring

theorem scaled_moment (h : Matches Pressure.coeff μ T) (s : F) {n : ℕ} (hn : 0 < n) :
    moment (mapBlocks (s * ·) T) (2*n) / 6 = D s μ n := by
  have hm := match_moment h (by omega : 0 < 2*n)
  have hu := match_ne_zero h
  rw [Rational.moment_scale, D]
  field_simp
  linear_combination -s ^ (2*n) * hm

/-- The same equality after embedding the unscaled coefficients in F. -/
theorem embedded_moment {B : Type*} [Field B] [CharZero B] (ι : B →ₐ[ℚ] F)
    {m : B} {A : Blocks B} (h : Matches Pressure.coeff m A) (s : F)
    {n : ℕ} (hn : 0 < n) :
    moment (mapBlocks (fun b => s * ι b) A) (2*n) / 6 = D s (ι m) n :=
  scaled_moment (h.map ι) s hn

/-- Project the coefficient of t^k onto the zero Laurent exponent. -/
def logCT (T : Blocks F) (k : ℕ) : F :=
  (coeff k (logOf (LogDet.detSeries (symbol T)))).coeff 0

theorem logCT_mul (T : Blocks F) {k : ℕ} (hk : 0 < k) :
    (k : F) * logCT T k = -moment T k := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have h := LogDet.coeff_logDet_mul (symbol T) n
  have e : (n : Laurent F) + 1 = AddMonoidAlgebra.single 0 ((n : F) + 1) := by
    change (n : Laurent F) + 1 = algebraMap F (Laurent F) ((n : F) + 1)
    rw [map_add, map_natCast, map_one]
  rw [e, mul_comm] at h
  have he := congrArg (fun f : Laurent F => f.coeff 0) h
  simpa only [logCT, moment, Nat.cast_succ, AddMonoidAlgebra.coeff_single_zero_mul,
    AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply] using he

/-- Φ in the X variable, with the constant term set to zero. -/
def phi (T : Blocks F) : PowerSeries F := mk fun n => -logCT T (2*n) / 3

theorem phi_derivative (h : Matches Pressure.coeff μ T) (s : F) (n : ℕ) :
    coeff n (X * d⁄dX (phi (mapBlocks (s * ·) T))) = D s μ n := by
  rw [Ising3D.coeff_X_mul_derivative, phi, coeff_mk]
  by_cases hn : n = 0
  · subst n
    have hz : Pressure.z 0 = 0 := by
      apply Int.cast_injective (α := ℚ)
      rw [Pressure.z_cast]
      norm_num
    simp [D, hz]
  rw [← scaled_moment h s (Nat.pos_of_ne_zero hn)]
  have hm := logCT_mul (mapBlocks (s * ·) T) (by omega : 0 < 2*n)
  rw [Nat.cast_mul, Nat.cast_ofNat] at hm
  linear_combination (-1/6 : F) * hm

theorem tau_derivative (h : Matches Pressure.coeff μ T) (s : F) (n : ℕ) :
    coeff n ((X - 1) * d⁄dX (phi (mapBlocks (s * ·) T))) = D s μ n - D s μ (n+1) := by
  rw [sub_mul, one_mul, map_sub, phi_derivative h s, ← coeff_succ_X_mul,
    phi_derivative h s]

theorem scaled_tau_decay [IsUltrametricDist F] (h : Matches Pressure.coeff μ T)
    {s : F} (hs : ‖s‖ < 1) :
    Tendsto (fun n => coeff n ((X - 1) * d⁄dX (phi (mapBlocks (s * ·) T))))
      atTop (𝓝 0) := by
  simp only [tau_derivative h]
  exact tau_decay hs μ

end Series
end Turns.Precision
