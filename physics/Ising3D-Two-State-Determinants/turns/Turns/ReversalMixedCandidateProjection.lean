import Turns.ReversalMixedCandidate
import Turns.ReversalMixedCandidatePositive

/-! # No active poles on either candidate branch, in every formal degree -/
noncomputable section
namespace Turns.ReversalMixed.CandidateFactors

open PowerSeries Reversal.ProjectionMoments Reversal.ProjectionMoments.Pole CandidateSupport
open Reversal.ProjectionMoments.Input.Formula (scalar)

variable {R : Type*} [CommRing R]

theorem scalar_X : scalar (φ R) X = C X := by
  change C (Pole.lift R (const X)) = C X
  congr 1
  ext d u
  rw [coeff_lift, const, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hu : u = 0
  · subst u
    simp only [ite_true, coeff_X]
    split <;> simp [AddMonoidAlgebra.one_def]
  · simp only [Ne.symm hu, ite_false, map_zero, coeff_X]
    split <;> simp [AddMonoidAlgebra.one_def, hu]

variable (D : Input R⟦X⟧) (j : Bool) (k h : R⟦X⟧)

theorem pos_support : Positive (pos (φ R) X D X j k h) := by
  have h₂ : Positive (2 : Double R) := by simpa only [map_ofNat] using Positive.scalar (2 : R⟦X⟧)
  have h₃ : Positive (3 : Double R) := by simpa only [map_ofNat] using Positive.scalar (3 : R⟦X⟧)

  have hf := Positive.one.add (Positive.X.mul (Positive.scalar (fs D X)))
  have hh := Positive.one.add (Positive.X.mul (Positive.scalar (hs D X)))
  have ha := Positive.X.mul (Positive.scalar (a k h))
  have hv := @Positive.phase R _
  have hsum := ((hv 0).add (hv 1)).add (hv 2)
  cases j
  · exact ((hf.pow 2).add (((h₂.mul ha).mul hf).mul hsum)).add
      ((h₃.mul (ha.pow 2)).mul ((((hv 0).mul (hv 1)).add ((hv 1).mul (hv 2))).add
        ((hv 2).mul (hv 0))))
  · exact ((h₃.mul hh).sub (h₂.mul hf)).add ((h₂.mul ha).mul hsum)

theorem neg_poly : Poly (neg (φ R) X D X j k h) := by
  have h₂ : Poly (2 : Double R) := by simpa only [map_ofNat] using Poly.const (2 : First R)
  have h₃ : Poly (3 : Double R) := by simpa only [map_ofNat] using Poly.const (3 : First R)
  have hc (x : R⟦X⟧) : Poly (scalar (φ R) x) := Poly.const _
  have hw (i : Fin 3) : Poly (φ R (W i)) := Poly.const _

  have hf := Poly.one.add (Poly.X.mul (hc (fs D X)))
  have hh := Poly.one.add (Poly.X.mul (hc (hs D X)))
  have hb := Poly.X.mul (hc (b D k h))
  have hsum := ((hw 0).add (hw 1)).add (hw 2)
  cases j
  · exact ((h₃.mul hh).sub (h₂.mul hf)).add ((h₂.mul hb).mul hsum)
  · exact ((hf.pow 2).add (((h₂.mul hb).mul hf).mul hsum)).add
      ((h₃.mul (hb.pow 2)).mul ((((hw 0).mul (hw 1)).add ((hw 1).mul (hw 2))).add
        ((hw 2).mul (hw 0))))

theorem pos_constant : constantCoeff (pos (φ R) X D X j k h) = 1 := by
  cases j <;> simp [pos, factor₁, factor₂, map_ofNat]; ring

theorem neg_constant : constantCoeff (neg (φ R) X D X j k h) = 1 := by
  cases j <;> simp [neg, factor₁, factor₂, map_ofNat]; ring

variable {D j k h}

/-- The inverse factor is identically one in parameter degree zero.
For j = false the two nontrivial scalar terms cancel. -/
theorem Law.neg_zero (L : Law D X j k h) (hk : constantCoeff k = 1)
    (ha : constantCoeff D.a₀ = 0) (hr : constantCoeff D.ρ = 0)
    (hl : constantCoeff D.ℓ = 0) :
    PowerSeries.map constantCoeff (neg (φ R) X D X j k h) = 1 := by
  let ψ : R →+* First R := C.comp AddMonoidAlgebra.singleZeroRingHom
  have hrw (u : R⟦X⟧) : PowerSeries.map constantCoeff (scalar (φ R) u) =
      ψ (constantCoeff u) := by
    exact scalar_zero (R := R) u
  have hB := congrArg (ψ.comp constantCoeff) L.branch.2.2
  have h2 := congrArg (ψ.comp constantCoeff) L.half
  cases j <;> simp only [neg, factor₁, factor₂, Bool.false_eq_true, ite_false, ite_true,
      RingHom.comp_apply, map_mul, map_pow, map_ofNat, map_sub, map_add, map_X, hrw,
      hs, fs, b, map_one, hk, ha, hr, hl, constantCoeff_X, map_zero, mul_zero,
      zero_mul, add_zero, sub_zero, sub_self, mul_one] at hB h2 ⊢
  · linear_combination -X * hB
  · have hb : ψ (constantCoeff D.B) = 1 := by
      apply (IsUnit.of_mul_eq_one _ h2).mul_left_cancel
      linear_combination hB
    rw [hb]
    ring

/-- Polynomiality in Y for all active sectors and all parameter, phase and moment
orders. Only degreewise polynomiality is asserted. No uniform degree bound is used. -/
theorem branch_projected [Algebra ℚ R] {A : Input R⟦X⟧⟦X⟧} {k h : R⟦X⟧⟦X⟧}
    (L : Law A X j k h) (hk : constantCoeff k = 1)
    (ha : constantCoeff A.a₀ = 0) (hr : constantCoeff A.ρ = 0)
    (hl : constantCoeff A.ℓ = 0) (m r n : ℕ) (hm : 1 ≤ m) (hm3 : m ≤ 3) :
    Poly (Pole.projected A m r n) := by
  rw [Pole.projected, graded, ← scalar_X, L.split]
  exact log_split (pos_support _ _ _ _) (pos_constant _ _ _ _) (neg_poly _ _ _ _)
    (neg_constant _ _ _ _) (L.neg_zero hk ha hr hl) m r n hm hm3

end Turns.ReversalMixed.CandidateFactors
