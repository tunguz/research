import Turns.Reciprocal
import Turns.ReciprocalData

/-!
# Unconditional exclusion of the reciprocal spinor rule

The two integer certificates on the main chart have targets a nonzero
integer times H₄ and a nonzero integer times H₄⁷, respectively. Every
coefficient of each identity is checked by reduction in the kernel.
-/

noncomputable section

namespace Turns.Reciprocal
namespace Data
open Turns.PolyCheck

set_option maxHeartbeats 6000000
variable (x y : ℂ)

theorem ev_H4 : ev x y H4 = (Chart.traces x 1 y).h4 := by
  norm_num [H4, ev, evY, Chart.traces]
  ring

theorem ev_H6 : ev x y H6 = (Chart.traces x 1 y).h6 := by
  norm_num [H6, ev, evY, Chart.traces]
  ring

theorem ev_H8 : ev x y H8 = (Chart.traces x 1 y).h8 := by
  norm_num [H8, ev, evY, Chart.traces]
  ring

theorem ev_H10 : ev x y H10 = (Chart.traces x 1 y).h10 := by
  norm_num [H10, ev, evY, Chart.traces]
  ring

theorem ev_H12 : ev x y H12 = (Chart.traces x 1 y).h12 := by
  norm_num [H12, ev, evY, Chart.traces]
  ring

theorem ev_G8 : ev x y G8 = (Chart.traces x 1 y).G8 := by
  simp only [G8, ev_plus, ev_prod, ev_pwr, ev_H4, ev_H6, ev_H8, Chart.G8]
  norm_num [ev, evY]
  ring

theorem ev_G10 : ev x y G10 = (Chart.traces x 1 y).G10 := by
  simp only [G10, ev_plus, ev_prod, ev_pwr, ev_H4, ev_H6, ev_H10, Chart.G10]
  norm_num [ev, evY]
  ring

theorem ev_G12 : ev x y G12 = (Chart.traces x 1 y).G12 := by
  simp only [G12, ev_plus, ev_prod, ev_pwr, ev_H4, ev_H6, ev_H12, Chart.G12]
  norm_num [ev, evY]
  ring

theorem ev_GU : ev x y GU = (Chart.traces x 1 y).U := by
  simp only [GU, ev_plus, ev_prod, ev_pwr, ev_H4, ev_H6, Chart.U]
  norm_num [ev, evY]

theorem impossible : ¬ (Chart.traces x 1 y).Reduced 12 := by
  rintro ⟨h4, _, h8, h10, h12⟩
  apply PolyCheck.contradiction x y G8 G10 G12 F0 F1 F2 H4 denF denF_ne 1 checkF
  · rw [ev_G8, h8]
  · rw [ev_G10, h10 (by decide)]
  · rw [ev_G12, h12 le_rfl]
  · rw [ev_H4]
    exact h4

theorem impossible_quarter (hu : (Chart.traces x 1 y).U = 0) :
    ¬ (Chart.traces x 1 y).Reduced 10 := by
  rintro ⟨h4, _, h8, h10, _⟩
  apply PolyCheck.contradiction x y G8 G10 GU Q0 Q1 Q2 H4 denQ denQ_ne 7 checkQ
  · rw [ev_G8, h8]
  · rw [ev_G10, h10 le_rfl]
  · rw [ev_GU, hu]
  · rw [ev_H4]
    exact h4

end Data

open Gauge (full)

/-- No complex parameters match the physical pressure through degree twelve. -/
theorem no_fit12 (a b c d e l : ℂ) : ¬ Fits (full a b c d e) l 12 := by
  intro h
  obtain ⟨_, b', c', hm⟩ := h.reduce (by decide) le_rfl
  rcases Chart.split_match hm with ⟨t,x,y,hf⟩ | ⟨t,x,hf⟩
  · rw [Chart.specialize_plane] at hf
    exact Data.impossible x y (Chart.matches_iff.mp hf).1
  · exact Chart.axis_excluded x t l (by decide) hf

/-- At the fixed multiplier one quarter even degree ten is impossible. -/
theorem no_quarter_fit10 (a b c d e : ℂ) : ¬ Fits (full a b c d e) (1/4) 10 := by
  intro h
  obtain ⟨_, b', c', hm⟩ := h.reduce (by decide) (by decide)
  rcases Chart.split_match hm with ⟨t,x,y,hf⟩ | ⟨t,x,hf⟩
  · rw [Chart.specialize_plane] at hf
    obtain ⟨hr,hu⟩ := Chart.exists_quarter_match_iff.mp ⟨t,hf⟩
    exact Data.impossible_quarter x y hu hr
  · exact Chart.axis_quarter_excluded x t hf

theorem no_identity (a b c d e l : ℂ) : ¬ Walk.IsingIdentity l (full a b c d e) :=
  fun h => no_fit12 a b c d e l (fits_of_identity h 12)

end Turns.Reciprocal
