import Turns.ReversalPolesUniversalGrade
import Turns.ReversalProjectionMap

/-!
# Naturality of the ungraded symbol and its logarithm

All coefficient changes are performed at the original Y-adic order.
The Laurent phases retain finite support at every such order.
-/
noncomputable section
namespace Turns.ReversalMixed.Universal

open PowerSeries Reversal.ProjectionMoments Pole Pole.Explicit Projection.Jet

variable {K R S : Type*} [CommRing K] [CommRing R] [CommRing S]

theorem value_change (D : Input K) (ψ : K →+* R) (φ : Phases R →+* S) (y u : S) :
    Input.Formula.value D (φ.comp (pm ψ)) y u =
      Input.Formula.value (change ψ D) φ y u := by
  simp only [Input.Formula.value, Input.Formula.delta, Input.Formula.pairTerm,
    Input.Formula.H, Input.Formula.F, Input.Formula.L, change, RingHom.comp_apply, pm,
    Input.S, Input.w, Input.pair, V, W, const, map_add, map_sub, map_pow, map_mul,
    map_one, map_ofNat, AddMonoidAlgebra.mapRingHom_single]

def phases (K : Type*) [CommRing K] :=
  (Pole.lift (A K)).comp (pm (grade K))

theorem phases_coeff (f : Phases (Base K)) (ν : ℕ) (e : Exponents) :
    (coeff ν (phases K f)).coeff e = coeff ν (grade K (f.coeff e)) := by
  rw [phases, RingHom.comp_apply, coeff_lift, pm, AddMonoidAlgebra.coeff_mapRingHom]

theorem phases_t : phases K (const (t K)) = X := by
  ext1 n
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro e
  rw [phases_coeff, const, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split
  · rename_i h
    subst e
    rw [grade_t, coeff_X, coeff_X]
    split <;> simp
  · rename_i h
    rw [map_zero, map_zero, coeff_X]
    split
    · change 0 = (AddMonoidAlgebra.single (0:Exponents) (1:A K)).coeff e
      rw [AddMonoidAlgebra.coeff_single,Finsupp.single_apply,ite_eq_right h]
    · simp

variable (M B ρ ℓ p E q : K)

theorem change_data : change (grade K) (data M B ρ ℓ p E q) = family M B ρ ℓ p E q := by
  simp [change, data, family]

theorem tensor_graded :
    PowerSeries.map (phases K) (tensor M B ρ ℓ p E q) =
      graded (family M B ρ ℓ p E q) := by
  have h : (PowerSeries.map (phases K)).comp C = (Pole.φ (A K)).comp (pm (grade K)) := by
    apply RingHom.ext
    intro x
    rw [RingHom.comp_apply, map_C]
    rfl
  rw [tensor, value_map, h, map_X, map_C, phases_t, value_change, change_data]
  rfl

variable [Algebra ℚ K]

theorem H_graded :
    PowerSeries.map (phases K) (H M B ρ ℓ p E q) =
      logOf (graded (family M B ρ ℓ p E q)) := by
  rw [H, ← RepeatDegree.log_map _ _ (tensor_constant _ _ _ _ _ _ _), tensor_graded]

theorem graded_full (y ν : ℕ) (e : Exponents) :
    (coeff ν (coeff y (logOf (graded (family M B ρ ℓ p E q))))).coeff e =
      C (mk fun j => if j ≤ ν then (((coeff y (H M B ρ ℓ p E q)).coeff e).coeff (ν-j)).coeff j
        else 0) := by
  rw [← H_graded, coeff_map, phases_coeff, grade_full]

theorem graded_coeff (y ν j : ℕ) (e : Exponents) (hj : j ≤ ν) :
    coeff j (constantCoeff ((coeff ν (coeff y (logOf (graded (family M B ρ ℓ p E q))))).coeff e)) =
      (((coeff y (H M B ρ ℓ p E q)).coeff e).coeff (ν-j)).coeff j := by
  rw [graded_full, constantCoeff_C, coeff_mk, ite_eq_left hj]

end Turns.ReversalMixed.Universal
