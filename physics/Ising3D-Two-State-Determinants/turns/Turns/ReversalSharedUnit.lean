import Turns.ReversalSharedUnitNormal
import Turns.ReversalSharedUnitJet
import Turns.ReversalSharedUnitRes

/-!
# Excluding the shared chart with both coordinates units, through order 16

The first comparison gives E ≡ ±1 and Y ≡ 1. In the positive chart center
(E,Y) at (−5,−11), and in the negative chart at (−10,−8). In both cases
these integers kill the constant terms of the sixth and eighth equations
modulo 81. At the resulting weights (6,2,3,6,4), the nonzero contributions
of the prime 3 have weight two or three respectively. The kernel verifies
the displayed leading forms directly from the normalized equations.
-/
noncomputable section
namespace Turns.Reversal.Shared.Ux
open Jet
variable {K : Type*} [NormedField K] [IsUltrametricDist K]

omit [IsUltrametricDist K] in
private theorem good_pre {x : X K} {a b : ℤ} {s : ℝ} (he : ‖x.e‖ ≤ 1) (hy : ‖x.y‖ ≤ 1)
    (hg : Good s (centered a b x) unitWeight) : Good s x pre := by
  have hi : ‖x.i‖ ≤ s^4 := hg.i.le
  exact ⟨has_le (by rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) he).trans hi),
    has_le (by simpa using he), hg.t, hg.r, has_le (by simpa using hy), hg.i⟩

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

private theorem jet_plus {x : X K} (h₃ : ‖(3:K)‖ < 1) (he : ‖x.e‖ = 1)
    (ht : 0 < ‖x.t‖) (ht1 : ‖x.t‖ < 1) (hr : ‖x.r‖ < 1) (hi : ‖x.i‖ < 1)
    (hy : ‖x.y-1‖ < 1) (he1 : ‖x.e-1‖ < 1) (h : Equations x) : False := by
  have hY : ‖x.y‖ = 1 := same_norm norm_one (by rwa [norm_sub_rev])
  have hE' : ‖(centered (-5) (-11) x).e‖ < 1 := by
    have h6 : ‖(6:K)‖ < 1 := by
      rw [show (6:K) = 2*3 by norm_num, two_norm h₃]
      exact h₃
    convert add_lt he1 h6 using 2
    norm_num [centered]
    ring
  have hY' : ‖(centered (-5) (-11) x).y‖ < 1 := by
    have h12 : ‖(12:K)‖ < 1 := by
      rw [show (12:K) = 2*(2*3) by norm_num, two_norm h₃, two_norm h₃]
      exact h₃
    convert add_lt hy h12 using 2
    norm_num [centered]
    ring
  obtain ⟨s,hs,hs1,hp,hg,hm⟩ := unit_scale 2 (by decide) h₃ hE' ht ht1 hr hY' hi
  have hw := good_pre he.le hY.le hg
  apply hm
  apply unit_plus hs h₃ hp hg
  · have hz := initial hs hs1 h₃ hp hw hg (d:=6)
      (q:=[⟨1,1,0,0,0,0⟩, ⟨1,0,0,0,1,0⟩]) (by decide +kernel) h.sixth
    convert hz using 2
    norm_num [eval, Mon.eval, Mon.bare]
  · have hz := initial hs hs1 h₃ hp hw hg (d:=6)
      (q:=[⟨1,1,0,0,0,0⟩, ⟨1,0,1,0,0,1⟩, ⟨-1,0,0,0,1,0⟩]) (by decide +kernel) h.eighth
    convert hz using 2
    norm_num [eval, Mon.eval, Mon.bare]; ring
  · have hz := initial hs hs1 h₃ hp hw hg (d:=6)
      (q:=[⟨1,1,0,0,0,0⟩, ⟨3,0,0,0,0,1⟩, ⟨27,0,0,0,0,0⟩, ⟨1,0,0,2,0,0⟩, ⟨-1,0,1,0,0,1⟩]) (by decide +kernel) h.tenth
    convert hz using 2
    norm_num [eval, Mon.eval, Mon.bare]; ring
  · have hz := initial hs hs1 h₃ hp hw hg (d:=6)
      (q:=[⟨3,0,0,0,0,1⟩, ⟨-9,0,1,0,0,0⟩]) (by decide +kernel) h.twelfth
    convert hz using 2
    norm_num [eval, Mon.eval, Mon.bare]; ring
  · have hz := initial hs hs1 h₃ hp hw hg (d:=4)
      (q:=[⟨1,0,0,0,0,1⟩, ⟨1,0,2,0,0,0⟩]) (by decide +kernel) h.fourteenth
    convert hz using 2
    norm_num [eval, Mon.eval, Mon.bare]
  · have hz := initial hs hs1 h₃ hp hw hg (d:=6)
      (q:=[⟨1,0,0,2,0,0⟩, ⟨1,0,3,0,0,0⟩, ⟨-3,0,0,0,0,1⟩, ⟨-1,0,1,0,0,1⟩]) (by decide +kernel) h.sixteenth
    convert hz using 2
    norm_num [eval, Mon.eval, Mon.bare]; ring

private theorem jet_minus {x : X K} (h₃ : ‖(3:K)‖ < 1) (he : ‖x.e‖ = 1)
    (ht : 0 < ‖x.t‖) (ht1 : ‖x.t‖ < 1) (hr : ‖x.r‖ < 1) (hi : ‖x.i‖ < 1)
    (hy : ‖x.y-1‖ < 1) (he1 : ‖x.e+1‖ < 1) (h : Equations x) : False := by
  have hY : ‖x.y‖ = 1 := same_norm norm_one (by rwa [norm_sub_rev])
  have h9 : ‖(9:K)‖ < 1 := by
    rw [show (9:K) = 3^2 by norm_num, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) h₃ (by decide)
  have hE' : ‖(centered (-10) (-8) x).e‖ < 1 := by
    convert add_lt he1 h9 using 2
    norm_num [centered]
    ring
  have hY' : ‖(centered (-10) (-8) x).y‖ < 1 := by
    convert add_lt hy h9 using 2
    norm_num [centered]
    ring
  obtain ⟨s,hs,hs1,hp,hg,hm⟩ := unit_scale 3 (by decide) h₃ hE' ht ht1 hr hY' hi
  have hw := good_pre he.le hY.le hg
  apply hm
  apply unit_minus hs h₃ hp hg
  · have hz := initial hs hs1 h₃ hp hw hg (d:=6)
      (q:=[⟨1,0,0,0,1,0⟩, ⟨-1,1,0,0,0,0⟩]) (by decide +kernel) h.sixth
    convert hz using 2
    norm_num [eval, Mon.eval, Mon.bare]; ring
  · have hz := initial hs hs1 h₃ hp hw hg (d:=6)
      (q:=[⟨-1,1,0,0,0,0⟩, ⟨-1,0,0,0,1,0⟩, ⟨-1,0,1,0,0,1⟩]) (by decide +kernel) h.eighth
    convert hz using 2
    norm_num [eval, Mon.eval, Mon.bare]; ring
  · have hz := initial hs hs1 h₃ hp hw hg (d:=6)
      (q:=[⟨9,0,0,0,0,0⟩, ⟨1,0,0,2,0,0⟩, ⟨-1,1,0,0,0,0⟩, ⟨-1,0,1,0,0,1⟩]) (by decide +kernel) h.tenth
    convert hz using 2
    norm_num [eval, Mon.eval, Mon.bare]; ring
  · have hz := initial hs hs1 h₃ hp hw hg (d:=7)
      (q:=[⟨-3,0,0,0,0,1⟩]) (by decide +kernel) h.twelfth
    convert hz using 2
    norm_num [eval, Mon.eval, Mon.bare]; ring
  · have hz := initial hs hs1 h₃ hp hw hg (d:=4)
      (q:=[⟨1,0,2,0,0,0⟩, ⟨-1,0,0,0,0,1⟩]) (by decide +kernel) h.fourteenth
    convert hz using 2
    norm_num [eval, Mon.eval, Mon.bare]; ring
  · have hz := initial hs hs1 h₃ hp hw hg (d:=6)
      (q:=[⟨1,0,0,2,0,0⟩, ⟨-1,0,1,0,0,1⟩]) (by decide +kernel) h.sixteenth
    convert hz using 2
    norm_num [eval, Mon.eval, Mon.bare]; ring

theorem unit_conflict (h₃ : ‖(3:K)‖ < 1) {x : X K} (h : Small x) (hh : ‖x.e‖ = 1)
    (hf : ShortScaled x) : False := by
  obtain ⟨hr,hi,hy,he⟩ := unit_pre h₃ h hh hf
  obtain ⟨_,ht,ht1,_⟩ := h
  have H := equations (norm_pos_iff.mp ht) hf
  have hp : 0 < ‖(normal x).t‖ := by
    rw [normal,norm_pow]; exact pow_pos ht _
  have hq : ‖(normal x).t‖ < 1 := by
    rw [normal,norm_pow]; exact pow_lt_one₀ ht.le ht1 (by decide)
  have hr' : ‖(normal x).r‖ < 1 := by
    rw [normal,norm_div,norm_pow,div_lt_one (pow_pos ht _)]; exact hr
  have hi' : ‖(normal x).i‖ < 1 := by
    rw [normal,norm_div,norm_pow,div_lt_one (pow_pos ht _)]; exact hi
  rcases he with he|he
  · exact jet_plus (x:=normal x) h₃ hh hp hq hr' hi' hy he H
  · exact jet_minus (x:=normal x) h₃ hh hp hq hr' hi' hy he H

end Turns.Reversal.Shared.Ux
