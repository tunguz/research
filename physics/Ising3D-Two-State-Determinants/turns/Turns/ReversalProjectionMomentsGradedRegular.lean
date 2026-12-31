import Turns.ReversalProjectionMomentsGrading

/-!
# Denominators of the full graded quotient

Positive degrees of the logarithm are treated by normalization at the
leading determinant. At degree zero every active sector vanishes and the
inactive sector is polynomial at every fixed a₀ order.
-/

noncomputable section
namespace Turns.Reversal.ProjectionMoments.Pole
open PowerSeries Input.Formula RepeatDegree

variable {R S U : Type*} [CommRing R] [CommRing S] [CommRing U]

theorem value_map (f : S →+* U) (A : Input R) (ψ : Phases R →+* S) (y t : S) :
    f (value A ψ y t) = value A (f.comp ψ) (f y) (f t) := by
  simp only [value, delta, pairTerm, H, F, L, map_add, map_sub, map_mul, map_pow, map_one,
    RingHom.comp_apply]

def φ₀ (R : Type*) [CommRing R] : Phases R⟦X⟧ →+* First R :=
  (PowerSeries.map constantCoeff).comp (φ R)

theorem scalar_zero (a : R⟦X⟧) :
    Input.Formula.scalar (φ₀ R) a = C (const (constantCoeff a)) := by
  change PowerSeries.map constantCoeff (C (lift R (const a))) = _
  rw [map_C, ← coeff_zero_eq_constantCoeff_apply]
  congr 1
  ext e
  rw [coeff_lift, const, const, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply, Finsupp.single_apply, coeff_zero_eq_constantCoeff_apply]
  split <;> simp

theorem phase_zero (j : Fin 3) : φ₀ R (V j) = C (V j) := by
  change PowerSeries.map constantCoeff (C (lift R (V j))) = _
  rw [map_C, ← coeff_zero_eq_constantCoeff_apply]
  congr 1
  ext e
  rw [coeff_lift, V, V, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply, Finsupp.single_apply, coeff_zero_eq_constantCoeff_apply]
  split <;> simp

variable (A : Input R⟦X⟧⟦X⟧) (M B : R)

structure AtBase (A : Input R⟦X⟧⟦X⟧) (M B : R) : Prop where
  hM : constantCoeff A.M = C M
  hB : constantCoeff A.B = C B
  ha : constantCoeff A.a₀ = 0
  hr : constantCoeff A.ρ = 0
  hl : constantCoeff A.ℓ = 0

theorem graded_base (h : AtBase A M B) : PowerSeries.map constantCoeff (graded A) = leading M B := by
  rw [graded, value_map, map_X, map_C, constantCoeff_X, map_zero]
  change value A (φ₀ R⟦X⟧) X 0 = _
  rw [base A (φ₀ R⟦X⟧) X, scalar_zero, scalar_zero, h.hM, h.hB]
  · simp_rw [phase_zero]
    rfl
  all_goals
    rw [scalar_zero]
    first | rw [h.ha] | rw [h.hr] | rw [h.hl]
    change C (AddMonoidAlgebra.singleZeroRingHom (0 : R⟦X⟧)) = _
    rw [map_zero, map_zero]

variable [Algebra ℚ R]

def projected (m r n : ℕ) : R⟦X⟧ :=
  output m r (coeff n (transpose _ (logOf (graded A))))

theorem graded_regular (h : AtBase A M B) (m r n : ℕ) (hm : m ≤ 3) (hn : 0 < n) :
    Decay.Regular ((D M B m)^(3 * max (2*r) n + n + 1)) (projected A m r n) :=
  log_regular M B m r n hm hn (graded_good A) (graded_constant A)
    (graded_base A M B h) (graded_poly A)

end Turns.Reversal.ProjectionMoments.Pole
