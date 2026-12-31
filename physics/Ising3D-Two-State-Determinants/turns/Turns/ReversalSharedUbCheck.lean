import Turns.ReversalSharedUbRows
import Turns.ReversalSharedUbCases

/-! The exact low-order corrections and the five weighted initial forms. -/
namespace Turns.Reversal.Ub
open Shared.Ux (X Mon Weight eval)
set_option maxRecDepth 200000
set_option maxHeartbeats 5000000
set_option Elab.async false

def a : Poly := [⟨318,6,6,0,0,0⟩,⟨-150,6,0,2,0,0⟩,⟨-72,5,4,0,0,0⟩,⟨4380,4,6,0,0,0⟩,⟨-1152,4,3,1,0,0⟩,⟨-1088,4,0,2,0,0⟩,⟨14688,3,6,0,0,0⟩,⟨-528,3,4,0,0,0⟩,⟨-1152,3,3,1,0,0⟩,⟨-2304,3,0,2,0,0⟩,⟨48,3,0,0,0,1⟩,⟨32887,2,6,0,0,0⟩,⟨-1152,2,4,0,0,0⟩,⟨-5376,2,3,1,0,0⟩,⟨-1112,2,0,2,0,0⟩,⟨33168,1,6,0,0,0⟩,⟨-540,1,4,0,0,0⟩,⟨-4608,1,3,1,0,0⟩,⟨128,1,0,0,0,1⟩,⟨27360,0,6,0,0,0⟩,⟨-128,0,0,2,0,0⟩]

def b : Poly := [⟨3,2,2,0,0,0⟩,⟨24,1,1,1,0,0⟩,⟨8,0,2,0,0,0⟩,⟨24,0,1,1,0,0⟩]

def c : Poly := [⟨-60,6,6,0,0,0⟩,⟨12,6,0,2,0,0⟩,⟨6,5,4,0,0,0⟩,⟨-840,4,6,0,0,0⟩,⟨96,4,3,1,0,0⟩,⟨88,4,0,2,0,0⟩,⟨-2880,3,6,0,0,0⟩,⟨44,3,4,0,0,0⟩,⟨96,3,3,1,0,0⟩,⟨192,3,0,2,0,0⟩,⟨-6480,2,6,0,0,0⟩,⟨96,2,4,0,0,0⟩,⟨448,2,3,1,0,0⟩,⟨90,2,0,2,0,0⟩,⟨-6480,1,6,0,0,0⟩,⟨45,1,4,0,0,0⟩,⟨384,1,3,1,0,0⟩,⟨-5400,0,6,0,0,0⟩]

def A := scale 1 4 a
def B := scale 1 4 b
def C := scale 1 5 c

def diff (k : ℕ) : Poly :=
  scale 1 6 (cut k) ++ scale (-6) 5 (cut (k+1)) ++ scale 15 4 (cut (k+2)) ++
  scale (-20) 3 (cut (k+3)) ++ scale 15 2 (cut (k+4)) ++ scale (-6) 1 (cut (k+5)) ++
  cut (k+6)

def R18 : Poly :=
  scale 2 0 (diff 1) ++ scale (-1) 0 (mulP A (cut 0)) ++
    scale (-1) 0 (mulP B (scale 2 2 (cut 0) ++ scale (-1) 0 (cut 2)))

def R20 : Poly := diff 2 ++ scale (-1) 0 (mulP C (cut 0))

noncomputable def form (p : Poly) := (collect p).filterMap (Mon.keep w 12)
theorem c18 : form R18 = [] := by decide +kernel
theorem c20 : form R20 = [⟨2,0,6,2,0,0⟩,⟨2,0,0,0,0,2⟩,⟨1,0,0,4,0,0⟩] := by decide +kernel
theorem c32 : form (diff 8) = [⟨1,0,0,4,0,0⟩,⟨2,0,0,0,0,2⟩] := by decide +kernel
theorem c34 : form (diff 9) = [⟨2,0,0,2,0,1⟩] := by decide +kernel
theorem c36 : form (diff 10) = [] := by decide +kernel

theorem ca : a.filterMap (Mon.keep w 4) = [] := by decide +kernel
theorem cb : b.filterMap (Mon.keep w 2) = [⟨2,0,2,0,0,0⟩] := by decide +kernel
theorem cc : c.filterMap (Mon.keep w 4) = [] := by decide +kernel

def w' : Weight := ⟨⟨6,true⟩,⟨0,true⟩,⟨1,false⟩,⟨3,true⟩,⟨0,false⟩,⟨6,true⟩⟩
theorem c4 : p4.filterMap (Mon.keep w 4) = [⟨1,0,4,0,0,0⟩] := by decide +kernel
theorem c6 : p6.filterMap (Mon.keep w 6) = [⟨2,0,6,0,0,0⟩] := by decide +kernel
theorem c8 : p8.filterMap (Mon.keep w' 8) = [⟨-16,3,0,2,0,0⟩] := by decide +kernel
theorem c10 : p10.filterMap (Mon.keep w' 9) = [
  ⟨-240,1,2,2,0,0⟩, ⟨120,2,2,0,0,1⟩, ⟨-20,4,0,2,0,0⟩] := by decide +kernel

end Turns.Reversal.Ub
