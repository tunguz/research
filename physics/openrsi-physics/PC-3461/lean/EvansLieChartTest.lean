import EvansLieChartVector
import EvansDisplacementData

/-! Check the five radial gauge generators against all coordinate
components, keeping the latitude, radius and frequency symbolic. -/
set_option autoImplicit false
set_option maxHeartbeats 80000000
set_option maxRecDepth 32768
noncomputable section
namespace PC3461.Evans.Symbol

def xiPrime (i k l : Idx) : Scalar :=
  let f := xiBasis i l
  match k.val with
  | 0 => Scalar.w * f.v
  | 2 => f.dm
  | 4 => f.dr + Scalar.inv {r := 1} * Scalar.sum (fun u =>
      (xiBasis i u).v * (shiftLaw u l).expr)
  | _ => 0

def lieCoef (i j l : Idx) : Scalar :=
  Scalar.sum (fun k =>
    (xiBasis k l).v * diff (met i j) k +
    (met k j).v * xiPrime k i l + (met i k).v * xiPrime k j l)

def planeCoef (i j l : Idx) : Scalar :=
  Scalar.sum (fun t => (top i j t).v * (disp t l).expr)

theorem lie_test : ∀ i j l,
    Scalar.equal ⟨2^320,40,4⟩ (lieCoef i j l) (planeCoef i j l) = true := by
  decide +kernel

#print axioms lie_test
end PC3461.Evans.Symbol
