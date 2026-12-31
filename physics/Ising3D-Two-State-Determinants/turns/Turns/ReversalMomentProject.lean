import Turns.ReversalMomentExactFinal
import Turns.PrecisionProject

/-!
# From actual trace equations to vanishing principal coefficients

Apply the Laurent projection to (X−1)d/dX, not directly to log.
Its Taylor sequence consists of differences of adjacent Euler
coefficients. This keeps all divisors out of the uniform estimates.
-/
noncomputable section
namespace Turns.ReversalMoment
open Filter IsUltrametricDist Topology Walk MvPolynomial
open Reversal.Poles
open scoped LaurentPolynomial PowerSeries

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

def traceCoeff (f : K[T;T⁻¹]) (n : ℕ) : K :=
   PowerSeries.coeff n (Decay.expand f) * (n : K)

omit [IsUltrametricDist K] in
private theorem laurent_euler (f : K[T;T⁻¹]) : ∃ g : K[T;T⁻¹],
    (∀ n, PowerSeries.coeff n (Decay.expand g) = traceCoeff f n - traceCoeff f (n+1)) ∧
    ∀ k : ℤ, g.coeff k = (k : K) * f.coeff k := by
  obtain ⟨g,hg,h⟩ := Decay.exists_euler f
  refine ⟨g,?_,h⟩
  intro n
  rw [hg, sub_mul,one_mul,map_sub,PowerSeries.coeff_derivative]
  simp only [traceCoeff, Nat.cast_add, Nat.cast_one, sub_left_inj]
  cases n
  · simp
  · rw [PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_derivative,Nat.cast_succ]

variable {ι : Type*}

/-- The log expansion indexed by parameter monomials. The trace
identity here is against polynomials before imposing a match. -/
structure LogData (Y : Fin 8 → K) (ι : Type*) where
  f : ι → K[T;T⁻¹]
  small : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in cofinite, ∀ n, ‖traceCoeff (f i) n‖ < ε
  rows : ∀ n : ℕ, 0 < n → HasSum (fun i => traceCoeff (f i) n)
    (eval₂Hom (Int.castRingHom K) Y (reduced (2*n)))

private theorem scaled_trace (Q : K) {s : K} (hs : ‖s‖ < 1) :
    Tendsto (fun n : ℕ => Q * (Pressure.z (2*n) : K) * s^(2*n)) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => ‖Q‖ * ‖s‖^(2*n)) atTop (𝓝 0) := by
    have h₁ := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg s) hs).comp
      (show Tendsto (fun n : ℕ => 2*n) atTop atTop from
        tendsto_atTop_mono (fun n => by dsimp; omega : ∀ n : ℕ, id n ≤ 2*n) tendsto_id)
    simpa only [Function.comp_def,mul_zero] using h₁.const_mul ‖Q‖
  refine squeeze_zero_norm (fun n => ?_) h
  rw [norm_mul,norm_mul,norm_pow]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg _)
    (norm_intCast_le_one _ _)) (by positivity)

theorem LogData.project [CharZero K] {Q : ℚ} {s : K} {A B C : Mat K}
    (D : LogData (compressed A B C) ι) (hs : ‖s‖ < 1) (hr : Rows Q s A B C)
    {k : ℕ} (hk : 0 < k) : HasSum (fun i => (D.f i).coeff (-(k : ℤ))) 0 := by
  choose g he hg using fun i => laurent_euler (D.f i)
  let a (n : ℕ) := (Q : K) * (Pressure.z (2*n) : K) * s^(2*n)
  have hsum (n : ℕ) : HasSum (fun i => traceCoeff (D.f i) n) (a n) := by
    rcases n.eq_zero_or_pos with rfl|hn
    · have hz : Pressure.z 0 = 0 := by
        have hz := Pressure.z_cast 0
        norm_num at hz
        exact hz
      simp [a, hz, traceCoeff]
    simpa only [hr.equation _ (by omega : 0 < 2*n)] using D.rows n hn

  have hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in cofinite, ∀ k : ℤ, ‖(g i).coeff k‖ < ε := by
    intro ε hε
    filter_upwards [D.small ε hε] with i hi
    apply Precision.norm_coeff_lt hε
    intro n
    rw [he,sub_eq_add_neg]
    exact (norm_add_le_max _ _).trans_lt (max_lt (hi n) (by rw [norm_neg]; exact hi _))
  have heq (n : ℕ) : HasSum (fun i => PowerSeries.coeff n (Decay.expand (g i)))
      (a n - a (n+1)) := by
    simp only [he]
    exact (hsum n).sub (hsum _)
  have hd : Tendsto a atTop (𝓝 0) := scaled_trace _ hs
  have hd' : Tendsto (fun n => a n - a (n+1)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using hd.sub (hd.comp (tendsto_add_atTop_nat 1))
  have h := Precision.project_zero hu heq hd' (by omega : -(k : ℤ) < 0)
  have h' := h.mul_left ((↑(-(k : ℤ)) : K)⁻¹)
  have hn : (↑(-(k : ℤ)) : K) ≠ 0 := by exact_mod_cast (by omega : -(k : ℤ) ≠ 0)
  simpa only [hg,inv_mul_cancel_left₀ hn,mul_zero] using h'

end Turns.ReversalMoment
