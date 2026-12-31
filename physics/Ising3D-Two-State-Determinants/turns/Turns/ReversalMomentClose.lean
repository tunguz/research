import Turns.ReversalMomentSingle
import Turns.ReversalMomentAxisFaceSum

/-! # Reduction of the last pole to the one-axis extraction -/
noncomputable section
namespace Turns.ReversalMoment
open Reversal.Poles Walk

variable {K : Type} [NormedField K] [IsUltrametricDist K] [CharZero K]
    [CompleteSpace K] [IsAlgClosed K]

theorem oneAxis_extraction (h₃ : ‖(3:K)‖ < 1) (h : OneAxis K h₃) : Extraction K :=
  extract_both h₃ h (fun p e g b k => (Cone.pair_sum p e g b k).2)

theorem third_of_oneAxis {Q : ℚ} (hq : Q ≠ 0) {s : K} {A B D : Mat K}
    {Y : Pt (integers K)} (h : Normalized Q s A B D Y) (hs : ‖s‖ < 1)
    (hS : ThirdCase Y) (h₃ : ‖(3:K)‖ < 1) (ha : OneAxis K h₃) : False :=
  third hq h hs hS h₃ (oneAxis_extraction h₃ ha)

end Turns.ReversalMoment
