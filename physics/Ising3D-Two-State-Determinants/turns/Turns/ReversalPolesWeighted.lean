import Turns.ReversalPolesWalk

/-! # The weight variable in the six-coordinate chart -/
noncomputable section
namespace Turns.Reversal.Poles.RepeatWalk
open PowerSeries

variable {K : Type*} [CommRing K]

def specialize (x : Fin 6 → K) : MvPolynomial (Fin 6) K →+* K⟦X⟧ :=
  MvPolynomial.eval₂Hom C (fun i => C (x i) * X ^ Repeated.weight i)

theorem eval_weighted (x : Fin 6 → K) (m : ℕ) (P : MvPolynomial (Fin 6) K) :
    MvPolynomial.eval x (MvPolynomial.weightedHomogeneousComponent Repeated.weight m P) =
      coeff m (specialize x P) := by
  rw [MvPolynomial.weightedHomogeneousComponent_apply, map_sum,Finset.sum_filter]
  change _ = coeff m (MvPolynomial.eval₂ C (fun i => C (x i) * X ^ Repeated.weight i) P)
  rw [MvPolynomial.eval₂_eq,map_sum]
  refine Finset.sum_congr rfl ?_
  intro d _
  simp only [mul_pow,← pow_mul,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,
    ← map_pow, ← map_prod,coeff_C_mul, coeff_X_pow,MvPolynomial.eval_monomial,
    Finsupp.weight_apply,Finsupp.sum,Finsupp.prod,smul_eq_mul,Nat.mul_comm (d _)]
  split <;> simp_all [eq_comm]


theorem map_log {R S : Type*} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]
    (f : R →+* S) (P : R⟦X⟧) (h : constantCoeff P = 1) :
    PowerSeries.map f (logOf P) = logOf (PowerSeries.map f P) := by
  have hs : HasSubst (P - 1) := .of_constantCoeff_zero' (by simp [h])
  rw [logOf_eq, logOf_eq, ← map_one (PowerSeries.map f), ← map_sub]
  exact (map_subst (h := f) hs (log R)).trans (by rw [PowerSeries.map_log]; rfl)

theorem specialize_W {L : Type*} [Field L] (x : Fin 6 → L) (n : ℕ) (hn : n ≠ 0) :
    specialize x ((W L n).coeff 0) = MvPolynomial.eval₂Hom (Int.castRingHom _)
      (input (C (2:L)⁻¹) 0 (fun i => C (x i) * X ^ Repeated.weight i)) (T (2*n)) := by
  rw [← Polynomial.eval₂_at_zero]
  change Polynomial.eval₂RingHom (specialize x) 0 (integral _ n) = _
  rw [map_integral _ n hn]
  simp [Polynomial.eval₂RingHom,specialize]

end Turns.Reversal.Poles.RepeatWalk
