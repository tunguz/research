import EvansTransverseFlow
import EvansDecay

/-! Recover the triangular gauge response of the transported displacement
from the actual columns of G, in the compact coordinate t=5y/(5y+7). -/
open Set Filter Topology Matrix
set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
namespace PC3461.Evans
open Symbol

def movedJet (u : ℝ) (g : Amplitude) (y : ℝ) : Jet :=
  G y u *ᵥ displacement u g y

def compactRadius (y : ℝ) := 1 - 7 / (5*y+7)
def radialWeight (y : ℝ) := 1 + (7/5)*y⁻¹

theorem movedJet_radial (u : ℝ) (g : Amplitude) {y : ℝ} (hy : 0 < y) :
    radialWeight y * movedJet u g y 4 = radialCoeff (compactRadius y) * g 0 := by
  have he : Real.sqrt (lapseRatio (compactRadius y) / lapseRatio (5/12)) =
      lapseShift y := by
    unfold lapseShift
    congr 1
    norm_num [lapseRatio,compactRadius]
    field_simp
    ring
  rw [radialCoeff,he]
  norm_num [movedJet,G,disp,Fraction.zero,Fraction.val,Fraction.param,
    mulVec,dotProduct,Fin.sum_univ_succ,displacement_zero,radialWeight,fibre,compactRadius]
  field_simp
  ring

theorem movedJet_shear (u : ℝ) (g : Amplitude) (y : ℝ) (h0 : g 0 = 0) :
    movedJet u g y 8 = g 3 / 2 ∧ movedJet u g y 9 = g 4 / 2 := by
  norm_num [movedJet,G,disp,Fraction.zero,Fraction.val,Fraction.param,
    mulVec,dotProduct,Fin.sum_univ_succ,displacement_fixed u g h0]
  constructor <;> ring

theorem movedJet_time (u : ℝ) (g : Amplitude) {y : ℝ} (hy : 0 < y)
    (h0 : g 0 = 0) (h3 : g 3 = 0) :
    ((19/14)*fibre (compactRadius y)) * (radialWeight y * movedJet u g y 2) =
      -lapseRatio (compactRadius y) * g 1 := by
  norm_num [movedJet,G,disp,Fraction.zero,Fraction.val,Fraction.param,
    mulVec,dotProduct,Fin.sum_univ_succ,displacement_fixed u g h0,h3,radialWeight,
    lapseRatio,fibre,compactRadius]
  field_simp
  ring

theorem movedJet_hopf (u : ℝ) (g : Amplitude) {y : ℝ} (hy : 0 < y)
    (h0 : g 0 = 0) (h1 : g 1 = 0) (h4 : g 4 = 0) :
    movedJet u g y 5 = fibre (compactRadius y) * g 2 := by
  norm_num [movedJet,G,disp,Fraction.zero,Fraction.val,Fraction.param,
    mulVec,dotProduct,Fin.sum_univ_succ,displacement_fixed u g h0,h1,h4,
    fibre,compactRadius]
  left
  field_simp
  ring

#print axioms movedJet_radial
#print axioms movedJet_shear
#print axioms movedJet_time
#print axioms movedJet_hopf
end PC3461.Evans
