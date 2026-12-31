import Turns.ReversalMixedMatchInverse

/-! # Reading the coefficient of a double pole after clearing a cube -/
noncomputable section
namespace Turns.ReversalMixed.Phase
open PowerSeries

theorem test₂ {R : Type*} [CommRing R] [Nontrivial R] (G : Decay.PoleGroup R)
    (hp : Decay.PoleGroup.factor (1:R) ∈ G.pole) (f : R⟦X⟧)
    (a b c : R) (p : Polynomial R)
    (h : f*(1-X)^3 = C a + C b*(1-X) + C c*(1-X)^2 + (↑p:R⟦X⟧)*(1-X)^3) :
    2*coeff 1 (G.test (X*derivative f)) - coeff 2 (G.test (X*derivative f)) = 2*b := by
  have hu : IsUnit (1-X : R⟦X⟧) := isUnit_iff_constantCoeff.mpr (by simp)
  obtain ⟨u,h₁⟩ := hu.exists_left_inv
  let A : ℕ → R := fun i => if i = 0 then c else if i = 1 then b else a
  let g : ℕ → R⟦X⟧ := fun i => C (A i)*u^(i+1)
  have hg (i : ℕ) : g i * (1-X)^(i+1) = C (A i) := by
    rw [show g i = C (A i)*u^(i+1) from rfl, mul_assoc, ← mul_pow, h₁, one_pow, mul_one]
  have hd : f = (↑p:R⟦X⟧) + ∑ i ∈ Finset.range (1+2), g i := by
    apply (hu.pow 3).mul_right_cancel
    rw [h,show 1+2 = (3:ℕ) from rfl,Finset.sum_range_succ,
      Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_zero]
    have h₀ := hg 0
    have h₂ := hg 1
    have h₃ := hg 2
    norm_num [A] at h₀ h₂ h₃
    linear_combination -(1-X)^2*h₀ - (1-X)*h₂ - h₃
  rw [hd]
  have hr : (↑p:R⟦X⟧) ∈ G.split.right :=
    G.right_iff.mpr ⟨1,G.away.one_mem,Decay.Regular.polynomial _⟩
  have he := (Match.fraction_sum G isUnit_one hp hr (N:=1) (f:=g) (a:=A)
    (by intro i _; simpa using hg i)).2
  simpa [A] using he

end Turns.ReversalMixed.Phase
