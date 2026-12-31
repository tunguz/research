import Turns.ReversalProjectionMomentsConvergence

/-! # Integral numerators of the Laurent Euler projections -/
noncomputable section
namespace Turns.Reversal.ProjectionMoments.Pole.Explicit
open PowerSeries Decay

variable {R : Type*} [CommRing R] (S : Subring R)
    {M B ρ ℓ p E q : R} (hM : M ∈ S) (hB : B ∈ S) (hρ : ρ ∈ S) (hℓ : ℓ ∈ S)
    (hp : p ∈ S) (hE : E ∈ S) (hq : q ∈ S)

include hM hB

theorem factor_integral (m : ℕ) : (↑(D M B m) : R⟦X⟧) ∈ psRing S := by
  have hf {a : R} (ha : a ∈ S) : (↑(PoleGroup.factor a) : R⟦X⟧) ∈ psRing S := by
    rw [PoleGroup.factor, Polynomial.coe_sub,Polynomial.coe_one,Polynomial.coe_mul,
      Polynomial.coe_C,Polynomial.coe_X]
    apply (psRing S).sub_mem (psRing S).one_mem
    apply (psRing S).mul_mem
    · intro j
      rw [coeff_C]
      split <;> simp [ha]
    · intro j
      rw [coeff_X]
      split <;> simp
  unfold D
  split
  · rw [Polynomial.coe_one]; exact (psRing S).one_mem
  · rw [Polynomial.coe_mul,Polynomial.coe_pow]
    exact (psRing S).mul_mem ((psRing S).pow_mem (hf (S.sub_mem hM hB)) _)
      (hf (S.add_mem hM (S.mul_mem (natCast_mem S _) hB)))

variable [Algebra ℚ R]
include hρ hℓ hp hE hq

/-- Multiplying by Yᴺ clears negative powers. Thus the numerator of the Euler
derivative is obtained by subtracting N times the cleared logarithm, before
clearing the remaining Dₘ factors. -/
theorem numerator (N m : ℕ) (hm : m ≤ 3) :
    let F := cleared M B ρ ℓ p E q N m
    ∃ (d : ℕ) (P : Polynomial R),
      (X * d⁄dX F - (N : R⟦X⟧) * F) * (↑(D M B m ^ d) : R⟦X⟧) = (P : R⟦X⟧) ∧ ∀ n, P.coeff n ∈ S := by
  intro F
  have hF : Localized (D M B m) F := cleared_local _ _ _ _ _ _ _ _ _ hm
  have hN : Localized (D M B m) (N : R⟦X⟧) := by
    have h := Localized.polynomial (A := D M B m) (Polynomial.C (N : R))
    rwa [Polynomial.coe_C,map_natCast PowerSeries.C] at h
  obtain ⟨d,P,hP⟩ := hF.euler.add (hN.mul hF).neg
  rw [← sub_eq_add_neg] at hP
  refine ⟨d,P,hP,?_⟩
  have h : (X * d⁄dX F - (N : R⟦X⟧) * F) ∈ psRing S := by
    intro j
    rw [map_sub,show X * d⁄dX F = (Diff.eu S).d F from rfl,
      Diff.coeff_eu,coeff_natCast_mul,← sub_mul]
    exact (cleared_both S hM hB hρ hℓ hp hE hq N m j).2
  intro n
  rw [← Polynomial.coeff_coe, ← hP, Polynomial.coe_pow]
  exact mem_psRing.mp ((psRing S).mul_mem h
    ((psRing S).pow_mem (factor_integral S hM hB m) d)) n

end Turns.Reversal.ProjectionMoments.Pole.Explicit
