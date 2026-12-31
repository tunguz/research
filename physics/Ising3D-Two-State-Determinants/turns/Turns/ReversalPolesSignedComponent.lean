import Turns.ReversalPolesSignedIndex

/-! # Explicit and implicit powers of the signed moment

A graded phase coefficient depends only on the explicit variable,
whereas the signed moment contributes only to the implicit variable.
The two extractions commute and have independent degrees.
-/

noncomputable section
namespace Turns.ReversalMixed.Universal.Signed
open Turns.Reversal.ProjectionMoments Pole Explicit PowerSeries Finset
open scoped Polynomial

variable {K : Type*} [CommRing K]

theorem signed_map (e : ℤ) :
    signed K e = PowerSeries.map C (omegaSeries K e + 2 * xi K e) := by
  rw [signed,signed_eq,signed_eq]
  have h : omegaSeries (K⟦X⟧) e = PowerSeries.map C (omegaSeries K e) := by
    ext1 n
    rw [omega_coeff,coeff_map,omega_coeff,map_pow,map_intCast]
  split <;> simp only [map_neg,h]

theorem signed_product (e : Exponents) (c : K⟦X⟧) (r j : ℕ) :
    coeff j (coeff r (C c * signed K e.1 * signed K e.2.1 * signed K e.2.2)) =
      coeff j c * coeff r (kernel K e) := by
  rw [signed_map,signed_map,signed_map,mul_assoc,mul_assoc,
    ← map_mul,← map_mul,coeff_C_mul,coeff_map,coeff_mul_C]
  simp only [kernel,mul_assoc]

theorem graded_component
    (F : Phases K[X][X]) (A : Phases K⟦X⟧⟦X⟧) (ν j r : ℕ) (hj : j ≤ ν)
    (ha : ∀ e, A.coeff e = C (PowerSeries.mk fun d =>
      if d ≤ ν then ((F.coeff e).coeff (ν-d)).coeff d else 0)) :
    coeff j (coeff r (project A (signed K) (signed K) (signed K))) =
      component F (ν-j) j r := by
  have hsub : A.coeff.support ⊆ F.coeff.support := by
    intro e he
    by_contra h
    apply Finsupp.mem_support_iff.mp he
    rw [ha,Finsupp.notMem_support_iff.mp h]
    have hz : (PowerSeries.mk (fun d => if d ≤ ν then
        (((0 : K[X][X]).coeff (ν-d)).coeff d) else 0) : K⟦X⟧) = 0 := by
      ext1; simp
    rw [hz,map_zero]
  rw [component,project,Finsupp.sum_of_support_subset _ hsub _ (by intros; simp),map_sum,map_sum]
  apply sum_congr rfl
  intro e _
  rw [ha,signed_product,coeff_mk,ite_eq_left hj]

variable [Algebra ℚ K]

theorem coeff_full (M B ρ ℓ p E q : K) (n N : ℕ) :
    coeff n (full M B ρ ℓ p E q N) =
      ∑ i ∈ window N, ρ^move i * coeff (n+move i)
        (fullPiece M B ρ ℓ p E q i.1.2 i.1.1 i.2) := by
  rw [full, Decay.PoleGroup.coeff_tail, fullCleared, map_sum]
  refine sum_congr rfl fun i hi => ?_
  have h := move_le _ i hi
  rw [mul_assoc, coeff_X_pow_mul', ite_eq_left (by omega),
    show n+N-(N-move i) = n+move i by omega, coeff_C_mul]

end Turns.ReversalMixed.Universal.Signed
