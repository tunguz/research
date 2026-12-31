import Magnetization.Activity
import Magnetization.InterpolateTaylor
import Magnetization.Inversion

open Polynomial IsingGalois
noncomputable section
namespace Magnetization

def RealGroups : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → ∀ i : ℕ, (1.001:ℝ)^i ≤ n →
    ∀ y ∈ Set.Ico (0:ℝ) 1,
      let a := (1.001:ℝ)^i
      |(frequencyGroup amplitude n i).eval y| ≤
        C * Real.exp (-0.999 * n * entropy (a/n)) *
          max (a / Real.sqrt n) (Real.sqrt n / a) * response (1 / Real.sqrt n)

theorem localize (hr : RealGroups) (hc : ComplexTemperature)
    (hQ : ∀ n : ℕ, 0 < n → Cpoly n = (1-X)^n * Bpoly n)
    (hΔ : ∀ n : ℕ, 0 < n → (1/2:ℝ) / Real.sqrt n ≤ response (1 / Real.sqrt n)) :
    DerivativeEstimate := by
  obtain ⟨A,hA,hr⟩ := hr
  obtain ⟨B,hB,ht⟩ := interpolate_taylor
  let C := max A 96000
  have hC : 0 < C := lt_of_lt_of_le hA (le_max_left _ _)
  refine ⟨B*C, by positivity, fun n hn => ?_⟩
  obtain ⟨N,hN,hnN,hs⟩ := exists_group_count hn
  refine ⟨N,frequencyGroup amplitude n,?_,hs,?_⟩
  · rw [activity_expansion n (hQ n hn), frequencyGroup_sum _ hN hnN]
  intro i hi
  let a := (1.001:ℝ)^i
  let d := response (1 / Real.sqrt n)
  have hp : 1 ≤ a := one_le_pow₀ (by norm_num)
  have ha : 0 < a := zero_lt_one.trans_le hp
  have hn' : (0:ℝ) < n := by positivity
  have hd : 0 ≤ d := (show 0 ≤ (1/2:ℝ) / Real.sqrt n by positivity).trans (hΔ n hn)
  have hs' := scaleRatio_pos hn' ha
  let L := C * d * scaleRatio n a
  have hL : 0 ≤ L := by unfold L; positivity
  have he : B * C * d * a ^ 2 * scaleRatio n a = B * a^2 * L := by unfold L; ring
  change TaylorBounds _ _ a (B * C * d * a ^ 2 * scaleRatio n a)
  rw [he]
  refine ht hp hL (fun y hy => ?_) (fun Y hY => ?_)
  · apply (hr n hn i (hs i hi) y hy).trans
    change A * _ * scaleRatio n a * d ≤ _
    calc
      _ ≤ C * Real.exp (-0.999 * n * entropy (a/n)) * scaleRatio n a * d := by
        gcongr
        exact le_max_left _ _
      _ = _ := by unfold L; ring
  · have hc' : 48000 / (1/2:ℝ) ≤ C := by
      norm_num
      exact le_max_right _ _
    have H := frequencyGroup_growth_scaled (U := amplitude) hn i hY
      (fun j hj => hc j (Finset.mem_Icc.mp hj).1 Y hY)
      (Real.sqrt_pos.mpr hn') (by norm_num : 0 < (1/2:ℝ)) (hΔ n hn) hc'
    refine H.trans_eq ?_
    rw [sub_eq_add_neg, Real.exp_add]
    unfold L d scaleRatio a
    ring_nf

end Magnetization
