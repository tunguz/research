import Turns.Decay
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.Ring

/-!
# Integrality of the weighted principal coefficients

At each parameter monomial, §5 of `research/directional_turns/cyclic.md` gives
an integral Taylor expansion of X ∂/∂X applied to a Laurent polynomial in τ.
Shift the coefficients by one place and multiply by X − 1 to obtain the
Euler derivative τ ∂/∂τ. Its Laurent coefficient at −k is −k Pₖ.
-/

noncomputable section

namespace Turns.Decay

open scoped Polynomial PowerSeries LaurentPolynomial

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Taylor integrality descends to every Laurent coefficient. The coefficient
ring map may be arbitrary, so the result works with every choice of subring. -/
theorem lift_of_expand {φ : R →+* S} {g : R⟦X⟧} {f : S[T;T⁻¹]}
    (he : PowerSeries.map φ g = expand f) :
    ∃ p : R[T;T⁻¹], AddMonoidAlgebra.mapRingHom ℤ φ p = f := by
  refine LaurentPolynomial.reduce_to_polynomial_of_mul_T f
    (Q := fun h ↦ ∀ g, PowerSeries.map φ g = expand h →
      ∃ p, AddMonoidAlgebra.mapRingHom ℤ φ p = h) ?_ ?_ g he
  · intro p u hu
    rw [expand_toLaurent] at hu
    let n := (p.comp (1 - Polynomial.X)).natDegree + 1
    let q := PowerSeries.trunc n u
    refine ⟨(q.comp (1 - Polynomial.X)).toLaurent, expand_injective ?_⟩
    rw [expand_map, expand_toLaurent, reflect_twice, ← Polynomial.polynomial_map_coe]
    unfold q
    rw [← PowerSeries.trunc_map, hu, PowerSeries.trunc_coe_eq_self (Nat.lt_succ_self _),
      expand_toLaurent]
  · intro h ih u hu
    have ht (i : ℤ) : AddMonoidAlgebra.mapRingHom ℤ φ (LaurentPolynomial.T i) =
        LaurentPolynomial.T i := by
      rw [LaurentPolynomial.T, AddMonoidAlgebra.mapRingHom_single, map_one]
      rfl
    obtain ⟨p, hp⟩ := ih (u * expand (LaurentPolynomial.T 1)) (by
      rw [map_mul, hu, ← expand_map, ht, map_mul])
    refine ⟨p * LaurentPolynomial.T (-1), ?_⟩
    rw [map_mul, hp, ht, LaurentPolynomial.mul_T_assoc, add_neg_cancel,
      LaurentPolynomial.T_zero, mul_one]

/-- Laurent monomials are eigenvectors of (X − 1) ∂/∂X, with their signed exponents
as eigenvalues. Descending induction uses the invertibility of 1 − X. -/
private theorem euler_monomial (a : R) (z : ℤ) :
    (PowerSeries.X - 1) * d⁄dX (expand (LaurentPolynomial.C a * LaurentPolynomial.T z)) =
      (z : R⟦X⟧) * expand (LaurentPolynomial.C a * LaurentPolynomial.T z) := by
  let M (i : ℤ) := expand (LaurentPolynomial.C a * LaurentPolynomial.T i)
  let P (i : ℤ) := (PowerSeries.X - 1) * d⁄dX (M i) = (i : R⟦X⟧) * M i
  have hu : IsUnit (1 - PowerSeries.X : R⟦X⟧) := (tauUnit R).isUnit
  have step (i : ℤ) : P (i + 1) ↔ P i := by
    have hm : M (i + 1) = M i * (1 - PowerSeries.X) := by
      unfold M
      rw [LaurentPolynomial.T_add, ← mul_assoc, map_mul]
      congr 1
      rw [expand, LaurentPolynomial.eval₂_T, zpow_one]
      rfl
    have hl : (PowerSeries.X - 1) * d⁄dX (M (i + 1)) =
        ((PowerSeries.X - 1) * d⁄dX (M i) + M i) * (1 - PowerSeries.X) := by
      rw [hm, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_sub,
        PowerSeries.derivative_one, PowerSeries.derivative_X]
      ring
    unfold P
    rw [hl, hm, Int.cast_add, Int.cast_one, ← mul_assoc, hu.mul_left_inj,
      add_mul, one_mul, add_left_inj]
  change P z
  induction z using Int.induction_on with
  | zero => simp [P, M, expand]
  | succ n ih => exact (step _).mpr ih
  | pred n ih => exact (step _).mp (by simpa using ih)

/-- The Euler derivative in the Laurent coordinate, given by its Taylor
expansion and its action on every Laurent coefficient. -/
theorem exists_euler (f : R[T;T⁻¹]) :
    ∃ q : R[T;T⁻¹], expand q = (PowerSeries.X - 1) * d⁄dX (expand f) ∧
      ∀ k : ℤ, q.coeff k = (k : R) * f.coeff k := by
  induction f using LaurentPolynomial.induction_on' with
  | add f g hf hg =>
    obtain ⟨p, hp, cp⟩ := hf
    obtain ⟨q, hq, cq⟩ := hg
    refine ⟨p + q, ?_, fun k ↦ ?_⟩
    · rw [map_add, hp, hq, map_add, map_add, mul_add]
    · rw [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add,
        Finsupp.add_apply, Finsupp.add_apply, cp, cq, mul_add]
  | C_mul_T z a =>
    refine ⟨LaurentPolynomial.C ((z : R) * a) * LaurentPolynomial.T z, ?_, fun k ↦ ?_⟩
    · rw [euler_monomial, map_mul LaurentPolynomial.C, mul_assoc,
        map_mul expand, expand, LaurentPolynomial.eval₂_C, map_intCast]
    · rw [← LaurentPolynomial.single_eq_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T,
        AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
        Finsupp.single_apply, Finsupp.single_apply]
      by_cases h : z = k <;> simp [h]

/-- An integral Taylor expansion of X∂ₓ f guarantees integral weighted Laurent
coefficients. No division by k or by the residue characteristic occurs. -/
theorem weighted_coeff_mem {φ : R →+* S} {f : S[T;T⁻¹]}
    (h : ∀ n, PowerSeries.coeff n (PowerSeries.X * d⁄dX (expand f)) ∈ φ.range)
    (k : ℤ) : (k : S) * f.coeff k ∈ φ.range := by
  have hd (n : ℕ) : ∃ r, φ r = PowerSeries.coeff n (d⁄dX (expand f)) := by
    rw [← PowerSeries.coeff_succ_X_mul]
    exact h _
  choose a ha using hd
  have he : PowerSeries.map φ (PowerSeries.mk a) = d⁄dX (expand f) := by
    refine PowerSeries.ext fun n ↦ ?_
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, ha]
  obtain ⟨q, hq, cq⟩ := exists_euler f
  obtain ⟨p, hp⟩ := lift_of_expand (φ := φ) (f := q)
    (g := (PowerSeries.X - 1) * PowerSeries.mk a) (by
      rw [map_mul, map_sub, PowerSeries.map_X, map_one, he, hq])
  rw [← cq, ← hp, AddMonoidAlgebra.coeff_mapRingHom]
  exact ⟨_, rfl⟩

/-- The principal coefficient Pₖ is taken at τ^(-k). -/
theorem weighted_principal_mem {φ : R →+* S} {f : S[T;T⁻¹]}
    (h : ∀ n, PowerSeries.coeff n (PowerSeries.X * d⁄dX (expand f)) ∈ φ.range)
    (k : ℕ) : (k : S) * f.coeff (-(k : ℤ)) ∈ φ.range := by
  simpa using φ.range.neg_mem (weighted_coeff_mem h (-(k : ℤ)))

/-- This covers k = 1, 2, 8 over a valuation ring of residue characteristic 3. -/
theorem principal_mem_of_unit {φ : R →+* S} {f : S[T;T⁻¹]}
    (h : ∀ n, PowerSeries.coeff n (PowerSeries.X * d⁄dX (expand f)) ∈ φ.range)
    {k : ℕ} (hk : IsUnit (k : R)) : f.coeff (-(k : ℤ)) ∈ φ.range := by
  obtain ⟨r, hr⟩ := weighted_principal_mem h k
  obtain ⟨u, hu⟩ := hk
  refine ⟨↑u⁻¹ * r, ?_⟩
  rw [map_mul, hr, ← map_natCast φ, ← hu, ← mul_assoc, ← map_mul,
    Units.inv_mul, map_one, one_mul]

end Turns.Decay
