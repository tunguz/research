import Turns.ReversalFirstReduction
import Turns.ReversalFirstTableHigher
import Turns.ReversalShared

/-! # Exclusion of the first uniform pole from the shared polynomial rows -/

noncomputable section
namespace Turns.ReversalFirst
open Reversal.Poles

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CharZero K]
  [IsAlgClosed K] [CompleteSpace K] {A B C : Walk.Mat K} {Q : ℚ} {s : K}

/-- All remaining table inputs concern the second scale after reaching
the shared eigenvalue. The first-scale argument requires none of them. -/
theorem excluded (h₃ : ‖(3:K)‖ < 1) (hdata : Reversal.Shared.Tables K) (hQ : Q ≠ 0)
    (hs : s ≠ 0) (hs1 : ‖s‖ < 1) (h : Rows Q s A B C)
    (ha : ‖A.trace‖ = 1) (hb : ‖B.trace‖ < 1) (hr : ‖C.trace/2‖ < 1)
    (hd : ‖A.det‖ < 1) (he : ‖B.det‖ < 1)
    (hg : ‖(A*B).trace‖ < 1) (hh : ‖(A*C).trace‖ < 1) (hi : ‖(B*C).trace‖ < 1) :
    False := by
  obtain ⟨t,A',B',C',δ,ht,_,h',hK,_,hx,hr',hb',hi',hL⟩ :=
    to_shared h₃ hs hs1 h ha hb hr hd he hg hh hi
  exact Reversal.Shared.excluded h₃ hdata hQ ht h' hK hx hr' hb' hi' hL

end Turns.ReversalFirst
