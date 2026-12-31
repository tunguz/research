import Turns.ReversalProjectionMomentsOrders
import Turns.ReversalProjectionMap

/-! # A common scaling of all five small parameters

The explicit a₀ marker supplies a compensating power cʲ. The final
change of scale absorbs that power without dividing by c.
-/
noncomputable section
namespace Turns.Reversal.ProjectionMoments.Pole
open PowerSeries Input.Formula Turns.Projection.Jet

variable {R S : Type*} [CommRing R] [CommRing S]

def stretch (A : Input R) (c : R) : Input R :=
  { A with p := c*A.p, E := c*A.E, q := c*A.q }

theorem stretch_value (A : Input R) (ψ : Phases R →+* S) (y t : S) (c : R) :
    value A ψ y (Input.Formula.scalar ψ c * t) = value (stretch A c) ψ y t := by
  let ct := Input.Formula.scalar ψ c * t
  have hf (i : Fin 3) : F A ψ y ct i = F (stretch A c) ψ y t i := by
    simp only [ct, F, L, Input.S, Input.w, stretch, map_mul, map_sub, map_add, scalar_const,
      map_ofNat]
    ring
  have hh (i : Fin 3) : H A ψ y ct i = H (stretch A c) ψ y t i := by
    simp only [ct, H, L, Input.S, Input.w, stretch, map_mul, map_sub, map_add, scalar_const,
      map_ofNat]
    ring
  have hk (i j : Fin 3) : pairTerm A ψ y ct i j = pairTerm (stretch A c) ψ y t i j := by
    simp only [ct, pairTerm, Input.pair, Input.w, stretch, map_mul, scalar_const]
    ring
  change value A ψ y ct = _
  simp only [value, delta, hf, hh, hk]

theorem rescale_C (x y : R) : rescale x (C y) = C y := by
  ext1 j
  rw [coeff_rescale, coeff_C]
  split
  · subst j; simp
  · simp

theorem rescale_lift (x : R) (P : Phases R⟦X⟧) :
    rescale (const x) (lift R P) = lift R (pm (rescale x) P) := by
  induction P using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add P Q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | single e a =>
    rw [lift,pm,AddMonoidAlgebra.mapRingHom_single,AddMonoidAlgebra.liftNCRingHom_single,
      AddMonoidAlgebra.liftNCRingHom_single]
    change rescale (algebraMap R (Phases R) x)
      (PowerSeries.map (algebraMap R (Phases R)) a * C (AddMonoidAlgebra.single e 1)) = _
    rw [map_mul, rescale_map, rescale_C]
    rfl

theorem rescale_phi (x : R) :
    (PowerSeries.map (rescale (const x))).comp (φ R) = (φ R).comp (pm (rescale x)) := by
  apply RingHom.ext
  intro P
  rw [RingHom.comp_apply, φ, RingHom.comp_apply, map_C, rescale_lift]
  rfl

theorem value_pm (ψ : R →+* S) (A : Input R) {U : Type*} [CommRing U]
    (f : Phases S →+* U) (y t : U) :
    value A (f.comp (pm ψ)) y t = value (change ψ A) f y t := by
  simp only [value, delta, pairTerm, F, H, L, change, pm, Input.S, Input.w, Input.pair, V, W,
    const, RingHom.comp_apply, map_add, map_mul, map_sub, map_pow, map_one, map_ofNat,
    AddMonoidAlgebra.mapRingHom_single]

theorem scalar_phi_C (x : R) :
    Input.Formula.scalar (φ R) (C x) = C (C (const x)) := by
  change C (lift R (const (C x))) = _
  congr 1
  ext1 n
  ext e
  rw [coeff_lift, const, const, AddMonoidAlgebra.coeff_single, coeff_C, Finsupp.single_apply]
  split_ifs <;> simp_all [coeff_C, AddMonoidAlgebra.coeff_single]

theorem rescale_graded (x : R) (A : Input R⟦X⟧) :
    PowerSeries.map (rescale (const x)) (graded A) =
      graded (stretch (change (rescale x) A) (C x)) := by
  rw [graded, value_map, rescale_phi, value_pm, map_X, map_C, rescale_X, map_mul,
    ← scalar_phi_C, stretch_value]
  rfl

namespace Explicit
variable (M B ρ ℓ p E q c : R)

theorem stretch_family :
    stretch (change (rescale (C (C c))) (family M B ρ ℓ p E q)) (C (C (C c))) =
    change (sm (sm (rescale c))) (family M B (c*ρ) (c*ℓ) (c*p) (c*E) (c*q)) := by
  simp only [stretch, change, sm, family, val, map_C, map_X, map_mul, rescale_C, rescale_X]
  congr 1 <;> ring

variable [Algebra ℚ R]

theorem rescale_log :
    PowerSeries.map (rescale (const (C (C c)))) (logOf (graded (family M B ρ ℓ p E q))) =
    twice (pm (sm (rescale c))) (logOf (graded (family M B (c*ρ) (c*ℓ) (c*p) (c*E) (c*q)))) := by
  rw [← RepeatDegree.log_map _ _ (graded_constant _), rescale_graded, stretch_family,
    ← graded_map]
  exact RepeatDegree.log_map _ _ (graded_constant _)

theorem graded_scaling (m r n j : ℕ) :
    C (c^j) * piece M B (c*ρ) (c*ℓ) (c*p) (c*E) (c*q) m r n j =
      C (c^n) * piece M B ρ ℓ p E q m r n j := by
  ext1 y
  rw [coeff_C_mul, coeff_C_mul, piece, piece, RepeatDegree.coeff_transpose, RepeatDegree.coeff_transpose]
  simp only [projected, output, coeff_mk, RepeatDegree.coeff_transpose]
  rw [← coeff_rescale]
  have h := congrArg (fun F => coeff n (coeff y F)) (rescale_log M B ρ ℓ p E q c)
  simp only [twice, sm, coeff_map, coeff_rescale] at h
  rw [test_map, ← h]
  have he : const (C (C c)) ^ n = scalar R⟦X⟧ (C (c^n)) := by
    change (scalar R⟦X⟧ (C c))^n = _
    rw [map_pow C, map_pow]
  rw [he, mul_comm, test_mul_scalar, coeff_mul_C, mul_comm]


/-- Homogeneity in the five small parameters, before removing the negative
part of the Laurent expansion. No cancellation of powers of c is needed. -/
theorem cleared_homogeneous (N m : ℕ) :
    cleared M B (c*ρ) (c*ℓ) (c*p) (c*E) (c*q) N m =
      C (c^N) * cleared M B ρ ℓ p E q N m := by
  rw [cleared,cleared,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h := graded_scaling M B ρ ℓ p E q c m i.1.2 i.1.1 i.2
  have hN := ((index_iff N i).mp hi).1
  have he : C (c^N) = C (c^i.1.1) * C (c^i.1.2) := by rw [← hN, pow_add, map_mul]
  rw [he, mul_pow, map_mul, show c^move i = c^i.1.2 * c^i.2 from pow_add .., map_mul]
  linear_combination X^(N-move i) * C (c^i.1.2) * C (ρ^move i) * h

theorem nonnegative_homogeneous (N m : ℕ) :
    nonnegative M B (c*ρ) (c*ℓ) (c*p) (c*E) (c*q) N m =
      C (c^N) * nonnegative M B ρ ℓ p E q N m := by
  ext1 y
  rw [nonnegative, nonnegative, Decay.PoleGroup.coeff_tail, coeff_C_mul,
    Decay.PoleGroup.coeff_tail, cleared_homogeneous, coeff_C_mul]

theorem full_homogeneous (N : ℕ) :
    full M B (c*ρ) (c*ℓ) (c*p) (c*E) (c*q) N =
      C (c^N) * full M B ρ ℓ p E q N := by
  simp only [full_formula, nonnegative_homogeneous, Projection.total]
  ring

end Explicit
end Turns.Reversal.ProjectionMoments.Pole
