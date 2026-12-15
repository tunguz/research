import EvansJunctionODE
import Mathlib.Analysis.Analytic.Constructions

/-! Actual solutions for every rational matrix tail at the regular singular
AdS end, by analyticity at the origin. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Filter Topology Set
namespace PC3461.Evans.Infinity

abbrev Op := Jet →L[ℝ] Jet

def denominator (N : ℕ) (d : ℕ → ℝ) (z : ℝ) :=
  1 + z * ∑ i ∈ Finset.range N, z^i * d i

def rational (N : ℕ) (d : ℕ → ℝ) (A : Tail) (z : ℝ) : Op :=
  (denominator N d z)⁻¹ • ∑ i ∈ Finset.range N, z^i • A i

theorem rational_analytic (N : ℕ) (d : ℕ → ℝ) (A : Tail) :
    AnalyticAt ℝ (rational N d A) 0 := by
  have hd : AnalyticAt ℝ (denominator N d) 0 := by
    unfold denominator
    fun_prop
  unfold rational
  apply (hd.inv (by simp [denominator])).smul
  fun_prop

/-- An analytic matrix germ has a geometrically bounded coefficient sequence.
Summing norms at a single positive radius suffices in finite dimensions. -/
theorem analytic_tail {f : ℝ → Op} (hf : AnalyticAt ℝ f 0) :
    ∃ (K : ℝ) (H : Tail), 0 < K ∧ (∀ i, ‖H i‖ ≤ K^(i+1)) ∧
      ∀ᶠ z in 𝓝 0, tailValue H z = f z := by
  obtain ⟨p, hp⟩ := hf
  let H : Tail := p.coeff
  have hs : ∀ᶠ z in 𝓝 0, HasSum (fun n ↦ z^n • H n) (f z) := by
    simpa only [FormalMultilinearSeries.apply_eq_pow_smul_coeff, zero_add] using
      hp.eventually_hasSum
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨r, hr, he⟩ := (hpos.and (hs.filter_mono nhdsWithin_le_nhds)).exists
  let S := ∑' n, ‖r^n • H n‖
  let K := max r⁻¹ S
  have hk : 0 < K := lt_of_lt_of_le (inv_pos.mpr hr) (le_max_left _ _)
  refine ⟨K, H, hk, ?_, hs.mono (fun z hz ↦ hz.tsum_eq)⟩
  intro n
  have h : ‖r^n • H n‖ ≤ S := he.summable.norm.le_tsum n fun _ _ ↦ norm_nonneg _
  rw [norm_smul, norm_pow, Real.norm_eq_abs, abs_of_pos hr] at h
  calc
    ‖H n‖ = (r⁻¹)^n * (r^n * ‖H n‖) := by
      rw [inv_pow, inv_mul_cancel_left₀ (pow_ne_zero n hr.ne')]
    _ ≤ K^n * K := mul_le_mul (pow_le_pow_left₀ (by positivity) (le_max_left _ _) n)
      (h.trans (le_max_right _ _)) (by positivity) (by positivity)
    _ = _ := (pow_succ K n).symm

/-- Local existence for the rational system at the AdS end. The outer
constant term M₀ is fixed, and the full tail is any finite matrix
polynomial divided by a scalar polynomial with constant coefficient one.
The radius is independent of frequency and TT data when the tail is fixed. -/
theorem rational_solution (N : ℕ) (d : ℕ → ℝ) (A : Tail) :
    ∃ H : Tail, ∀ᶠ z in 𝓝 0, ∀ (w : ℝ) (a : Free),
      let V := value (series w H a)
      V 0 = seed w a ∧ DifferentiableAt ℝ V z ∧
        z • deriv V z = M₀ (V z) + z • rational N d A z (V z) := by
  obtain ⟨K,H,hk,h,he⟩ := analytic_tail (rational_analytic N d A)
  have hsmall : ∀ᶠ z : ℝ in 𝓝 0, |z| * K < 1 := by
    have ht : Continuous (fun z : ℝ ↦ |z| * K) := by fun_prop
    exact ht.continuousAt.eventually_lt_const (by simp)
  refine ⟨H, ?_⟩
  filter_upwards [he, hsmall] with z hz hs
  intro w a
  have hc := formal_series w H a
  refine ⟨?_, (termwise hc hk h hs).2.differentiableAt, ?_⟩
  · exact (value_zero _).trans (start _ _ _)
  · rw [← hz]
    exact radial_equation hc hk h hs

#print axioms rational_analytic
#print axioms analytic_tail
#print axioms rational_solution
end PC3461.Evans.Infinity
end
