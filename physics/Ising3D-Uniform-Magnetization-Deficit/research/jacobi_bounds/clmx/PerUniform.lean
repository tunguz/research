import PerSteps
import PerTiling
import PerPatch
import PerHigh
import PerLimit
import PerDouble

/-! The high-field limit turns the increment comparison into an
absolute estimate. Monotonicity under doubling then fixes the sign.
All constants and the lower cutoff for the side are field independent. -/

namespace Ising3D.Per
open ConstructiveQFT.Model.Ising3D.ScalingLimit Filter
open scoped Topology

private theorem on_multiples (ν : CriticalState) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, 0 < m → n ∣ m →
      ∀ h : ℝ, |pressure h m - pressure h n| ≤ C / (n : ℝ)^3 := by
  obtain ⟨b,hb,hpatch⟩ := exists_patch_bound ν
  have hstep : OnePatch b := by
    intro m n r _ _ d hr hside x g f hf
    exact patch_lift hb hpatch d hr hside x g f hf
  obtain ⟨C,hC,hf⟩ := increment_bound hb hstep
  refine ⟨C+C, add_pos hC hC, ?_⟩
  filter_upwards [hf, eventually_gt_atTop 0] with n he hn
  intro m hm d h
  let _ : NeZero m := ⟨hm.ne'⟩
  let _ : NeZero n := ⟨hn.ne'⟩
  have hlarge := ((high m).sub (high n)).sub_const (pressure 0 m - pressure 0 n)
  rw [sub_self, zero_sub] at hlarge
  have hz : |-(pressure 0 m - pressure 0 n)| ≤ C / (n : ℝ)^3 := by
    apply le_of_tendsto hlarge.abs
    refine Eventually.of_forall fun t => ?_
    have ht := he m hm d t
    simp only [pressure, dite_eq_right hm.ne', dite_eq_right hn.ne'] at ht ⊢
    convert ht using 2
    ring
  rw [abs_neg] at hz
  rw [add_div]
  have ht := abs_sub_le (pressure h m - pressure h n) (pressure 0 m - pressure 0 n) 0
  simp only [sub_zero] at ht
  apply ht.trans
  refine add_le_add ?_ hz
  convert he m hm d h using 2
  ring

/-- Existence and a uniform finite-size estimate in the applied field. -/
theorem uniform (ν : CriticalState) :
    ∃ (p : ℝ → ℝ) (C : ℝ), 0 < C ∧
      (∀ h, Tendsto (pressure h) atTop (𝓝 (p h))) ∧
      (∀ h n, 0 < n → p h ≤ pressure h n) ∧
      ∀ᶠ n : ℕ in atTop, ∀ h, pressure h n - p h ≤ C / (n : ℝ)^3 := by
  obtain ⟨C,hC,hcomp⟩ := on_multiples ν
  have ex (h : ℝ) : ∃ p : ℝ, Tendsto (pressure h) atTop (𝓝 p) ∧
      (∀ n, 0 < n → p ≤ pressure h n) := by
    obtain ⟨p,hp,hs,_⟩ := limit_of_multiples (pressure h) C hC.le
      (hcomp.mono fun _ he m hm d => he m hm d h) (by
        intro n hn
        let _ : NeZero n := ⟨hn.ne'⟩
        exact pressure_double_le n h)
    exact ⟨p,hp,hs⟩
  choose p hp hs using ex
  refine ⟨p,C,hC,hp,hs,?_⟩
  filter_upwards [hcomp, eventually_gt_atTop 0] with n he hn
  intro h
  have ht : Tendsto (fun k : ℕ => k*n) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_right k hn) tendsto_id
  apply le_of_tendsto (tendsto_const_nhds.sub ((hp h).comp ht))
  filter_upwards [eventually_gt_atTop 0] with k hk
  exact (abs_sub_le_iff.mp (he (k*n) (Nat.mul_pos hk hn) (Nat.dvd_mul_left n k) h)).2

end Ising3D.Per
#print axioms Ising3D.Per.uniform
