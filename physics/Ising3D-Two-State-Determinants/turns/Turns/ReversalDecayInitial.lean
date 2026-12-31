import Turns.ReversalDecayWeights
import Turns.ReversalProjectionJet

/-!
# The mixed-pole leading equations from unprojected sector rows

The powers of η mark total degree in (p,E,q), after rescaling that triple.
The two remaining weights keep the ℓ and ρ orders, without any comparison
of their sizes to η. Only polynomial identities are needed for the two
leading Euler derivatives.
-/
noncomputable section
namespace Turns.Projection.Mixed
open scoped PowerSeries Polynomial
open Polynomial Decay Decay.PoleGroup

variable {R k K : Type*} [CommRing R] [Field k] [NormedField K]
    (φ : R →+* K) (ρ : R →+* k) (hρ : ∀ a, ρ a ≠ 0 → IsUnit a)

def EulerRow (f : k⟦X⟧) (A p : k[X]) : Prop :=
  f * (↑(A*A) : k⟦X⟧) =
      (↑((X * derivative p)*A - p*(X * derivative A) : k[X]) : k⟦X⟧)

theorem EulerRow.eq {f g : k⟦X⟧} {A p : k[X]} (h : EulerRow f A p)
    (hu : IsUnit (↑A : k⟦X⟧)) (he : g * ↑A = (↑p : k⟦X⟧)) :
    f = PowerSeries.X * d⁄dX g := by
  have ht := h.trans (euler_fraction he).symm
  rw [coe_mul] at ht
  exact (hu.mul hu).mul_right_cancel ht

/-- Pure coefficient inputs, prior to valuation arguments. -/
structure Rows (M B : R) (P E Q : k) where
  j₀ : Degree → R⟦X⟧
  j₁ : Degree → R⟦X⟧
  j₂ : Degree → R⟦X⟧
  j₃ : Degree → R⟦X⟧
  z : Degree → R⟦X⟧
  sector : ∀ i, Sector M B (j₀ i) (j₁ i) (j₂ i) (j₃ i)
  divided : ∀ i, -6*z i = total (j₀ i) (j₁ i) (j₂ i) (j₃ i)
  one : ∀ i, i.1 < 1 → j₁ i = 0
  two : ∀ i, i.1 < 2 → j₂ i = 0
  three : ∀ i, i.1 < 3 → j₃ i = 0
  linear : EulerRow (PowerSeries.map ρ (j₁ (1,0,0))) (factor (ρ M)) (-(X*C P - C (2*E)*X^2))
  square : EulerRow (PowerSeries.map ρ (j₂ (2,0,0)))
    ((factor (ρ M - ρ B)*factor (ρ M + ρ B))^2)
    (-X^2 * numerator (ρ M) (ρ B) P E Q ^2)

variable [IsDomain R] [CharZero R] [CharP k 3]
  [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
  {M B η l r : R} {P E Q : k} {q y : K}
  (hφ : ∀ x, ‖φ x‖ ≤ 1) (hred : ∀ x, ‖φ x‖ < 1 → ρ x = 0)

include hφ hred hρ in
theorem Rows.initial (D : Rows ρ M B P E Q) (hB : ρ B ≠ 0)
    (hη₀ : φ η ≠ 0) (hη : ‖φ η‖ < 1) (hl : ‖φ l‖ < 1) (hr : ‖φ r‖ < 1) (hy : ‖y‖ < 1)
    (hs : ∀ n : ℕ, 0 < n → HasSum
      (fun i => φ (weight η l r i) * φ (PowerSeries.coeff n (D.z i)))
      (q * (Pressure.z (2*n) : K) * y^n)) :
    Initial (ρ M) (ρ B) P E Q := by
  let S := SectorSeries.ofTraces φ ρ hρ hφ hy (weight_tendsto φ hη hl hr)
    D.sector D.divided hs
  obtain ⟨f,g,hf,hg⟩ := Jet.solutions (ρ M) (ρ B) P E Q
  have hw (d : ℕ) : S.w (d,0,0) ≠ 0 := by
    change φ (weight η l r (d,0,0)) ≠ 0
    simp only [weight,pow_zero,mul_one,map_pow]
    exact pow_ne_zero _ hη₀
  have sole' (d : ℕ) (i : Degree) (h : ‖S.w (d,0,0)‖ ≤ ‖S.w i‖) (hi : d ≤ i.1) :
      i = (d,0,0) := sole φ hη hl hr hη₀ hi h
  refine S.initial hφ hred hB (hw 1) (hw 2) ?_ ?_ ?_ hf hg ?_ ?_
  · intro i hi h
    exact D.one i (lt_of_not_ge fun h' => hi (sole' 1 i h h'))
  · intro i hi h
    exact D.two i (lt_of_not_ge fun h' => hi (sole' 2 i h h'))
  · intro i hi
    apply D.three
    by_contra! h
    have he := sole' 2 i hi (by omega)
    rw [he] at h
    exact (by decide : ¬3 ≤ 2) h
  · exact D.linear.eq (Jet.units _) hf
  · apply D.square.eq _ hg
    rw [coe_pow,coe_mul]
    exact ((Jet.units _).mul (Jet.units _)).pow _

end Turns.Projection.Mixed
