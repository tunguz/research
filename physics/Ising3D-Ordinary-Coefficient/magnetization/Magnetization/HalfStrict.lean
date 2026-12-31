import Magnetization.PinInduction
import Magnetization.PinOne
import Magnetization.PinMany
import Magnetization.HalfPositive
import Magnetization.PartitionFlip

/-! The finite real-part inequality on a complete graph with every
interaction positive. The single-field case uses spin inversion. In the
induction step, testing the boundary at phase π rules out equality of the
two real pinned partition sums. -/

open scoped ComplexConjugate

namespace Magnetization

variable {V : Type*} [DecidableEq V] {J : V → V → ℝ} {s : Finset V}

set_option maxHeartbeats 700000 in
theorem pin_step (hJ : ∀ i j, 0 < J i j ∧ J i j < 1)
    (hJs : ∀ i j, J i j = J j i) : PinStep J := by
  intro s v hv z hz hw hw' hp ih o ho
  have hJ' : ∀ i j, 0 < J i j ∧ J i j ≤ 1 := fun i j ↦ ⟨(hJ i j).1, (hJ i j).2.le⟩
  have ha := configSum_pos (s := s) (z := pinned J v z) hJ'
    (fun i hi ↦ (pin_disk hJ (hz i hi)).1)
  obtain ⟨hA, hpin⟩ := pin_outcome hp ha o
  change 0 < (configSum J s (radial (pinned J v z)) (fun _ ↦ 1)).re at ha
  rw [← pin_radial hJ v z] at ha hpin
  have hr (i : V) (_hi : i ∈ s) : conj (radial z i) = radial z i := by simp [radial]
  have hr' (i : V) (_hi : i ∈ s) : conj (pinned J v (radial z) i) =
      pinned J v (radial z) i := by simp [pinned, radial]
  have hAr := configSum_real J s hr' (f := fun _ ↦ 1) (by simp)
  have hCr := configSum_real J s hr' (f := spinAt o) (conj_spinAt o)
  unfold HalfAt
  simp only [configSum_insert J hv]
  by_cases hex : ∃ i ∈ s, ‖z i‖ < 1
  · have hb := minusSum_pos hJ' (s := s) (z := z) (fun i hi ↦ (hz i hi).1) v
    have hBr := minusSum_real J s v hr (f := fun _ ↦ 1) (by simp)
    have hDr := minusSum_real J s v hr (f := spinAt o) (conj_spinAt o)
    have bd (u : ℂ) (hu : ‖u‖ = 1) := ih hex z (by simp) u hu
    have bdo (u : ℂ) (hu : ‖u‖ = 1) := pin_boundary hv hu (bd u hu o ho)
    have bdv (u : ℂ) (hu : ‖u‖ = 1) :=
      pin_boundary hv hu (bd u hu v (Finset.mem_insert_self _ _))
    simp only [configSum_spin_outside J hv, minusSum_spin_self, mul_neg,
      ← sub_eq_add_neg] at bdv
    refine pin_many hA ha hb hAr hBr hCr hDr hw hw' hpin
      (bdv 1 (by simp)).2.1 (bdo 1 (by simp)).2.1
      (fun u hu ↦ (bdo u hu).1) (fun u hu ↦ (bdv u hu).2.2)
      (fun u hu ↦ (bdo u hu).2.2) ?_
    have hneg := pin_ne (ih hex (radial z) (by simp [radial]) (-1) (by simp))
    rw [pin_update J hv, neg_one_mul, ← sub_eq_add_neg] at hneg
    exact hneg
  · have hz1 : ∀ i ∈ s, ‖z i‖ = 1 :=
      fun i hi ↦ (hz i hi).2.eq_or_lt.resolve_right (fun h ↦ hex ⟨i, hi, h⟩)
    have hzR : ∀ i ∈ s, ‖radial z i‖ = 1 := by
      intro i hi
      simp [radial, hz1 i hi]
    have hprod : (∏ i ∈ s, radial z i) = 1 :=
      Finset.prod_eq_one fun i hi ↦ by simp [radial, hz1 i hi]
    have hp1 : ‖∏ i ∈ s, z i‖ = 1 := by rw [norm_prod]; exact Finset.prod_eq_one hz1
    refine pin_one hA ha hw hw' hpin hp1 (minusSum_flip hv hJs hz1)
      (minusSum_spin_flip hv hJs hz1 ho) ?_ ?_
    · rw [minusSum_flip hv hJs hzR, hprod, one_mul]
      exact hAr
    · rw [minusSum_spin_flip hv hJs hzR ho, hprod, one_mul]
      exact congrArg Neg.neg hCr

theorem config_half_strict (hJ : ∀ i j, 0 < J i j ∧ J i j < 1)
    (hJs : ∀ i j, J i j = J j i) {z : V → ℂ}
    (hz : ∀ i ∈ s, 0 < ‖z i‖ ∧ ‖z i‖ < 1) {o : V} (ho : o ∈ s) :
    (configSum J s (fun i ↦ (‖z i‖ : ℂ)) (spinAt o) /
      configSum J s (fun i ↦ (‖z i‖ : ℂ)) (fun _ ↦ 1)).re ≤
      (configSum J s z (spinAt o) / configSum J s z (fun _ ↦ 1)).re :=
  (pin_induction hJ (pin_step hJ hJs) s z (fun i hi ↦ ⟨(hz i hi).1, (hz i hi).2.le⟩)
    ⟨o, ho, (hz o ho).2⟩ o ho).2.2

end Magnetization
