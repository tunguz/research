import Turns.ReversalNecComplexTransfer
import Turns.ReversalNecessary
import Turns.ReversalNecessaryAlgebra
import Turns.RationalComplex
import Turns.PrecisionDecay
import Mathlib.NumberTheory.Padics.Complex

/-!
# Necessary conditions on the original uniform three-block model

A zero discriminant at a specialized point alone would say nothing about
the discriminant at the original point. We preserve the zero status of
all eight tests simultaneously, using the reciprocal of each test that
is nonzero at the original point.

This establishes restrictions on the blocks of any proposed solution.
The repeated-root case itself is left open by these restrictions.
-/

namespace Turns.Reversal
open Walk

namespace Poles
open UniformPoint

variable {F : Type*} [Field F] [CharZero F]
variable {A B D : Mat F} {μ : F}

/-- The original multiplier is rational and can be retained along with
the vanishing pattern of any prescribed finite set of entry polynomials. -/
theorem specialize_at_three (h : Matches Pressure.coeff μ (ruleOf A B D))
    {ι : Type*} [Finite ι] (g : ι → Form) :
    ∃ (q : ℚ) (A' B' D' : Mat ℂ_[3]), q ≠ 0 ∧ algebraMap ℚ F q = μ ∧
      Matches Pressure.coeff (algebraMap ℚ ℂ_[3] q) (ruleOf A' B' D') ∧
      ∀ i, MvPolynomial.aeval (point A B D) (g i) = 0 ↔
        MvPolynomial.aeval (point A' B' D') (g i) = 0 := by
  obtain ⟨q,rfl⟩ := Rational.multiplier h
  obtain ⟨A',B',D',h',hp⟩ := UniformPoint.specialize ℂ_[3] h g
  have hq : q ≠ 0 := fun e => Precision.match_ne_zero h' (by rw [e,map_zero])
  exact ⟨q,A',B',D',hq,rfl,h',hp⟩

/-- Transfer the whole set of tests through a single simultaneous
specialization, with no algebraicity restriction on the entries. -/
theorem necessary_of_match (h : Matches Pressure.coeff μ (ruleOf A B D)) :
    Necessary A D := by
  obtain ⟨q,A',B',D',hq,_,h',hp⟩ := specialize_at_three h testForms
  simp only [eval_testForms] at hp
  have hn := necessary_at_three hq h'
  exact ⟨mt (hp 0).mp hn.trD, mt (hp 1).mp hn.detD,
    mt (hp 2).mp hn.trA, mt (hp 3).mp hn.trDiff,
    sub_eq_zero.mp ((hp 4).mpr (sub_eq_zero.mpr hn.disc)), mt (hp 5).mp hn.comm,
    fun e => hn.simple (sub_eq_zero.mp ((hp 6).mp (sub_eq_zero.mpr e))),
    mt (hp 7).mp hn.mixed⟩

theorem match_necessary_complex (h : Matches Pressure.coeff μ (ruleOf A B D)) :
    D.trace ≠ 0 ∧ D.det ≠ 0 ∧ A.trace ≠ 0 ∧ (A-D).trace ≠ 0 ∧
      (A-D).trace^2 = 4*(A-D).det := by
  have hn := necessary_of_match h
  exact ⟨hn.trD,hn.detD,hn.trA,hn.trDiff,hn.disc⟩

theorem match_more_complex (h : Matches Pressure.coeff μ (ruleOf A B D)) :
    (A*D-D*A).det ≠ 0 ∧ A.trace^2 ≠ 4*A.det ∧ (A*D).trace ≠ 0 := by
  have hn := necessary_of_match h
  exact ⟨hn.comm,hn.simple,hn.mixed⟩

theorem Necessary.square_zero (h : Necessary A D) :
    let t := (A-D).trace / 2
    let N := A-D - t • (1 : Mat F)
    t ≠ 0 ∧ N ≠ 0 ∧ N^2 = 0 :=
  ⟨div_ne_zero h.trDiff (by norm_num), genuine_repetition h.disc h.comm⟩

/-- Every matching difference block has a nonzero repeated eigenvalue
and a genuine nilpotent part. -/
theorem match_jordan (h : Matches Pressure.coeff μ (ruleOf A B D)) :
    let t := (A-D).trace / 2
    let N := A-D - t • (1 : Mat F)
    t ≠ 0 ∧ N ≠ 0 ∧ N^2 = 0 :=
  (necessary_of_match h).square_zero

end Poles

/-- Consequences for the unscaled complex blocks in the log-determinant identity. -/
theorem identity_necessary {μ : ℂ} {A B D : Mat ℂ}
    (h : IsingIdentity μ (rule A D fun _ _ => B)) :
    D.trace ≠ 0 ∧ D.det ≠ 0 ∧ A.trace ≠ 0 ∧ (A-D).trace ≠ 0 ∧
      (A-D).trace^2 = 4*(A-D).det :=
  Poles.match_necessary_complex ((identity_iff _ _).mp h)

theorem identity_more {μ : ℂ} {A B D : Mat ℂ}
    (h : IsingIdentity μ (rule A D fun _ _ => B)) :
    (A*D-D*A).det ≠ 0 ∧ A.trace^2 ≠ 4*A.det ∧ (A*D).trace ≠ 0 :=
  Poles.match_more_complex ((identity_iff _ _).mp h)

theorem identity_jordan {μ : ℂ} {A B D : Mat ℂ}
    (h : IsingIdentity μ (rule A D fun _ _ => B)) :
    let t := (A-D).trace / 2
    let N := A-D - t • (1 : Mat ℂ)
    t ≠ 0 ∧ N ≠ 0 ∧ N^2 = 0 :=
  Poles.match_jordan ((identity_iff _ _).mp h)

/-- A single finite coefficient cutoff suffices to force all eight conditions.
The argument does not specify a numerical value of the cutoff. -/
theorem necessary_finite :
    ∃ N : ℕ, ∀ (μ : ℂ) (A B D : Mat ℂ), Through N μ (rule A D fun _ _ => B) →
      D.trace ≠ 0 ∧ D.det ≠ 0 ∧ A.trace ≠ 0 ∧ (A-D).trace ≠ 0 ∧
      (A-D).trace^2 = 4*(A-D).det ∧ (A*D-D*A).det ≠ 0 ∧
      A.trace^2 ≠ 4*A.det ∧ (A*D).trace ≠ 0 := by
  obtain ⟨N,_,hN⟩ := Rational.finite_jet
  refine ⟨N, fun μ A B D ht => ?_⟩
  have h := (hN μ _ ht).1
  obtain ⟨hd,he,ha,htr,hr⟩ := identity_necessary h
  exact ⟨hd,he,ha,htr,hr,identity_more h⟩

end Turns.Reversal
