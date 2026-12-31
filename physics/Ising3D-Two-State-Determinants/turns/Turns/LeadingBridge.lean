import Turns.LeadingDecay
import Turns.Orders
import Turns.ScalarBridge

/-!
# From the one-active-label expansion to the complex exclusion

The normalized coefficients in the ultrametric field and the original
complex coefficients come from the same field. A nonzero common scale on
the ultrametric side preserves each vanishing statement. Straight entries
and the second diagonal turn are unrestricted at the scalar endpoint.
-/

namespace Turns.Leading

open CyclicAlgebra
open scoped LaurentPolynomial PowerSeries

variable {B F : Type*} [Field B] [NormedField F]

/-- Vanishing after scaling and embedding already holds over the common
coefficient field. -/
theorem descale {ι : B →+* F} {s : F} (hs : s ≠ 0)
    {c₁ x₁ u v c₂ : B}
    (h : s * ι c₁ = 0 ∧ s * ι x₁ = 0 ∧ (s * ι u) * (s * ι v) = 0 ∧ s * ι c₂ = 0) :
    c₁ = 0 ∧ x₁ = 0 ∧ u * v = 0 ∧ c₂ = 0 := by
  have h0 (z : B) (hz : s * ι z = 0) : z = 0 :=
    (map_eq_zero_iff ι ι.injective).mp ((mul_eq_zero.mp hz).resolve_left hs)
  obtain ⟨hc, hx, huv, hd⟩ := h
  refine ⟨h0 c₁ hc, h0 x₁ hx, ?_, h0 c₂ hd⟩
  rcases mul_eq_zero.mp huv with hu | hv
  · rw [h0 u hu, zero_mul]
  · rw [h0 v hv, mul_zero]

/-- The signed cyclic rule over the complex numbers, prior to any rescaling. -/
noncomputable def complexRule (ρ : B →+* ℂ) (a b : ℂ) (c₁ x₁ u v c₂ x₂ : B) :=
  Walk.rule !![a, 0; 0, b] !![ρ c₁, 0; 0, ρ c₂]
    (Walk.cyclicTurns !![ρ x₁, ρ u; ρ v, ρ x₂] !![ρ x₁, -ρ u; -ρ v, ρ x₂])

/-- Order two of the complex identity already implies the reversal
relation in the common coefficient field. -/
theorem reversal {ρ : B →+* ℂ} {μ a b : ℂ} {c₁ x₁ u v c₂ x₂ : B}
    (h : Walk.IsingIdentity μ (complexRule ρ a b c₁ x₁ u v c₂ x₂)) :
    c₁ ^ 2 + c₂ ^ 2 = 0 := by
  unfold complexRule at h
  apply (map_eq_zero_iff ρ ρ.injective).mp
  simpa [Matrix.trace, pow_two, Matrix.mul_apply, Fin.sum_univ_two] using h.reversal

theorem no_identity_of_endpoint (ρ : B →+* ℂ) (μ a b : ℂ) {c₁ x₁ u v c₂ x₂ : B}
    (h : c₁ = 0 ∧ x₁ = 0 ∧ u * v = 0 ∧ c₂ = 0) :
    ¬ Walk.IsingIdentity μ (complexRule ρ a b c₁ x₁ u v c₂ x₂) := by
  obtain ⟨rfl, rfl, huv, rfl⟩ := h
  have hzero : !![0, 0; 0, 0] = (0 : Walk.Mat ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [complexRule, map_zero, hzero]
  exact Scalar.no_cyclic_identity μ a b (ρ u) (ρ v) (ρ x₂) (by rw [← map_mul, huv, map_zero])

def scaledBlock (ι : B →+* F) (s : F) (c₁ x₁ u v c₂ x₂ : B) :=
  M (s * ι c₁) (s * ι x₁) (s * ι u) (s * ι v) (s * ι c₂) (s * ι x₂)

variable {R : Type*} [CommRing R] [IsUltrametricDist F]

/-- Section 5 under the stated analytic and trace-expansion hypotheses.
The multiplier is arbitrary. The scaled ultrametric expansion is used
only to force the triangular scalar case, which is excluded over ℂ. -/
theorem no_identity_of_decay (ι : B →+* F) (ρ : B →+* ℂ) (μ a b : ℂ)
    {I : Ideal R} [IsHausdorff I R] {φ : R →+* F}
    {x : Parameters F} {P : ℕ → F} {U : Full F} {c₁ x₁ u v c₂ x₂ : B}
    {s t : F} {G : ℕ → R[T;T⁻¹]} {L : R⟦X⟧}
    (hs : s ≠ 0) (hu : IsUnit (1 - U * scaledBlock ι s c₁ x₁ u v c₂ x₂).det)
    (ht : transform U (scaledBlock ι s c₁ x₁ u v c₂ x₂) = x.block)
    (hx : x.Small)
    (h₃ : ‖(3 : F)‖ < 1) (hφ : ∀ z, ‖φ z‖ ≤ 1)
    (h : TaylorPrincipalParts φ x P)
    (ht₀ : t ≠ 0) (hG : Decay.Uniform I G)
    (hL : ∀ n, Decay.HasAdicSum I (fun i => PowerSeries.coeff n (Decay.expand (G i)))
      (PowerSeries.coeff n L))
    (hd : Decay.Decays I L)
    (hp : ∀ k : ℕ, 0 < k → ∃ z : R,
      Decay.HasAdicSum I (fun i => (G i).coeff (-(k : ℤ))) z ∧ φ z = t * P k) :
    ¬ Walk.IsingIdentity μ (complexRule ρ a b c₁ x₁ u v c₂ x₂) := by
  intro hid
  have hrev := reversal hid
  have hrev' : (s * ι c₁) ^ 2 + (s * ι c₂) ^ 2 = 0 := by
    rw [mul_pow, mul_pow, ← mul_add, ← map_pow, ← map_pow, ← map_add, hrev, map_zero, mul_zero]
  have he := scalar_endpoint_of_decay hu ht hrev' hx h₃ hφ h ht₀ hG hL hd hp
  exact no_identity_of_endpoint ρ μ a b (descale hs he) hid

end Turns.Leading
