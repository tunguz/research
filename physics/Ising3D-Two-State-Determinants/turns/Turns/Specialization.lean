import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Nullstellensatz

/-!
# Simultaneous specialization of polynomial constraints

Only the variables have to be finite. The equations can include every coefficient
of a formal power series identity. A finite list of nonvanishing conditions can be
preserved by adjoining inverse variables, for instance for a multiplier or a minor.

For integer equations the input may lie in any characteristic-zero domain, including
the ring of `p`-adic integers. We pass to its fraction field before specializing.
-/

namespace Turns.Specialization

open MvPolynomial

variable {σ ι τ : Type*} [Finite σ]

section Field

variable {k F : Type*} [Field k] [Field F] [Algebra k F]
variable (L : Type*) [Field L] [Algebra k L] [IsAlgClosed L]

/-- A point over an extension of `k` specializes to one over an algebraically closed
extension satisfying every polynomial relation over `k` of the original point. -/
theorem exists_specialization (x : σ → F) :
    ∃ y : σ → L, ∀ p : MvPolynomial σ k, aeval x p = 0 → aeval y p = 0 := by
  let I : Ideal (MvPolynomial σ k) := vanishingIdeal k {x}
  have hI : I.IsPrime := by unfold I; infer_instance
  obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal I hI.ne_top
  obtain ⟨y, rfl⟩ := eq_vanishingIdeal_singleton_of_isMaximal L hM
  exact ⟨y, fun p hp => (mem_vanishingIdeal_singleton_iff y p).mp
    (hIM ((mem_vanishingIdeal_singleton_iff x p).mpr hp))⟩

/-- Preserve finitely many nonvanishing conditions simultaneously with all equations.
For each `j` the extra equation is `dⱼ · Xⱼ - 1 = 0`. -/
theorem exists_specialization_avoiding [Finite τ] (d : τ → MvPolynomial σ k)
    (x : σ → F) (hd : ∀ j, aeval x (d j) ≠ 0) :
    ∃ y : σ → L, (∀ p : MvPolynomial σ k, aeval x p = 0 → aeval y p = 0) ∧
      ∀ j, aeval y (d j) ≠ 0 := by
  let z : σ ⊕ τ → F := Sum.elim x fun j => (aeval x (d j))⁻¹
  obtain ⟨w, hw⟩ := exists_specialization (k := k) L z
  refine ⟨w ∘ Sum.inl, ?_, ?_⟩
  · intro p hp
    rw [← aeval_rename]
    apply hw
    rw [aeval_rename]
    exact hp
  · intro j
    have h := hw (rename Sum.inl (d j) * X (Sum.inr j) - 1)
    simp only [map_sub, map_mul, map_one, aeval_rename, aeval_X, sub_eq_zero] at h
    exact left_ne_zero_of_mul_eq_one (h (mul_inv_cancel₀ (hd j)))

end Field

section Rational

variable {F : Type*} [Field F] [CharZero F]

/-- Simultaneous algebraic solutions of an arbitrary family of rational equations. -/
theorem exists_algebraic_of_rat (p : ι → MvPolynomial σ ℚ)
    (x : σ → F) (hx : ∀ i, aeval x (p i) = 0) :
    ∃ y : σ → AlgebraicClosure ℚ, ∀ i, aeval y (p i) = 0 := by
  obtain ⟨y, hy⟩ := exists_specialization (k := ℚ) (AlgebraicClosure ℚ) x
  exact ⟨y, fun i => hy (p i) (hx i)⟩

/-- Simultaneous complex solutions of an arbitrary family of rational equations. -/
theorem exists_complex_of_rat (p : ι → MvPolynomial σ ℚ)
    (x : σ → F) (hx : ∀ i, aeval x (p i) = 0) :
    ∃ y : σ → ℂ, ∀ i, aeval y (p i) = 0 := by
  obtain ⟨y, hy⟩ := exists_specialization (k := ℚ) ℂ x
  exact ⟨y, fun i => hy (p i) (hx i)⟩

/-- All coordinates of a specialized point lie in a *single* number field.
In particular `F` may be the complex numbers, even for infinitely many equations. -/
theorem exists_numberField_of_rat_avoiding [Finite τ] (p : ι → MvPolynomial σ ℚ)
    (d : τ → MvPolynomial σ ℚ) (x : σ → F)
    (hx : ∀ i, aeval x (p i) = 0) (hd : ∀ j, aeval x (d j) ≠ 0) :
    ∃ K : IntermediateField ℚ (AlgebraicClosure ℚ), NumberField K ∧
      ∃ y : σ → K, (∀ i, aeval y (p i) = 0) ∧ ∀ j, aeval y (d j) ≠ 0 := by
  obtain ⟨z, hz, hdz⟩ := exists_specialization_avoiding (AlgebraicClosure ℚ) d x hd
  let K := IntermediateField.adjoin ℚ (Set.range z)
  let y : σ → K := fun i => ⟨z i, IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self i)⟩
  refine ⟨K, NumberField.of_module_finite ℚ K, y, ?_, ?_⟩
  · intro i
    rw [← map_eq_zero_iff K.val K.val.injective, comp_aeval_apply]
    exact hz (p i) (hx i)
  · intro j
    rw [← map_ne_zero_iff K.val K.val.injective, comp_aeval_apply]
    exact hdz j

/-- The number field conclusion with no nonvanishing constraints. -/
theorem exists_numberField_of_rat (p : ι → MvPolynomial σ ℚ)
    (x : σ → F) (hx : ∀ i, aeval x (p i) = 0) :
    ∃ K : IntermediateField ℚ (AlgebraicClosure ℚ), NumberField K ∧
      ∃ y : σ → K, ∀ i, aeval y (p i) = 0 := by
  obtain ⟨K, hK, y, hy, _⟩ :=
    exists_numberField_of_rat_avoiding p (τ := Empty) Empty.elim x hx (fun j => j.elim)
  exact ⟨K, hK, y, hy⟩

end Rational

section Integer

variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R]

omit [Finite σ] [IsDomain R] [CharZero R] in
/-- Viewing an integer polynomial over the rationals commutes with evaluation
along any ring homomorphism into a characteristic-zero field. -/
theorem aeval_int_map {F : Type*} [Field F] [CharZero F] (f : R →+* F)
    (x : σ → R) (p : MvPolynomial σ ℤ) :
    aeval (f ∘ x) (MvPolynomial.map (algebraMap ℤ ℚ) p) = f (aeval x p) :=
  (map_aeval_eq_aeval_map _ f (RingHom.ext_int _ _) p x).symm

/-- Specialize an integral system over a domain to an algebraically closed field.
The inverse needed for `d` exists in the fraction field even when `d(x)` is a nonunit. -/
theorem exists_of_int_nonzero (L : Type*) [Field L] [CharZero L] [IsAlgClosed L]
    (p : ι → MvPolynomial σ ℤ) (d : MvPolynomial σ ℤ) (x : σ → R)
    (hx : ∀ i, aeval x (p i) = 0) (hd : aeval x d ≠ 0) :
    ∃ y : σ → L, (∀ i, aeval y (p i) = 0) ∧ aeval y d ≠ 0 := by
  let f := algebraMap R (FractionRing R)
  let q := MvPolynomial.map (algebraMap ℤ ℚ) (σ := σ)
  have hd' : aeval (f ∘ x) (q d) ≠ 0 := by
    unfold q
    rw [aeval_int_map]
    exact (map_ne_zero_iff f (IsFractionRing.injective R _)).mpr hd
  obtain ⟨y, hy, hdy⟩ := exists_specialization_avoiding L (fun _ : Unit => q d)
    (f ∘ x) (fun _ => hd')
  have he (a : MvPolynomial σ ℤ) : aeval y (q a) = aeval y a :=
    aeval_int_map (RingHom.id L) y a
  refine ⟨y, fun i => ?_, ?_⟩
  · rw [← he]
    apply hy
    unfold q
    rw [aeval_int_map, hx, map_zero]
  · rw [← he]
    exact hdy ()

theorem exists_algebraic_of_int_nonzero (p : ι → MvPolynomial σ ℤ)
    (d : MvPolynomial σ ℤ) (x : σ → R) (hx : ∀ i, aeval x (p i) = 0)
    (hd : aeval x d ≠ 0) :
    ∃ y : σ → AlgebraicClosure ℚ, (∀ i, aeval y (p i) = 0) ∧ aeval y d ≠ 0 :=
  exists_of_int_nonzero (AlgebraicClosure ℚ) p d x hx hd

theorem exists_complex_of_int_nonzero (p : ι → MvPolynomial σ ℤ)
    (d : MvPolynomial σ ℤ) (x : σ → R) (hx : ∀ i, aeval x (p i) = 0)
    (hd : aeval x d ≠ 0) :
    ∃ y : σ → ℂ, (∀ i, aeval y (p i) = 0) ∧ aeval y d ≠ 0 :=
  exists_of_int_nonzero ℂ p d x hx hd

theorem exists_algebraic_of_int (p : ι → MvPolynomial σ ℤ)
    (x : σ → R) (hx : ∀ i, aeval x (p i) = 0) :
    ∃ y : σ → AlgebraicClosure ℚ, ∀ i, aeval y (p i) = 0 := by
  obtain ⟨y, hy, _⟩ := exists_algebraic_of_int_nonzero p 1 x hx (by simp)
  exact ⟨y, hy⟩

theorem exists_complex_of_int (p : ι → MvPolynomial σ ℤ)
    (x : σ → R) (hx : ∀ i, aeval x (p i) = 0) :
    ∃ y : σ → ℂ, ∀ i, aeval y (p i) = 0 := by
  obtain ⟨y, hy, _⟩ := exists_complex_of_int_nonzero p 1 x hx (by simp)
  exact ⟨y, hy⟩

end Integer

end Turns.Specialization
