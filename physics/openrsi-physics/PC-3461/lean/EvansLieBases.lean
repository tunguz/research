import EvansCutoffData

/-! Rational coefficients of the Lie derivative of an arbitrary radial
displacement in the selected harmonics. Their values are checked in
EvansLieBasesProof directly against the coordinate Lie formula. -/
set_option autoImplicit false
noncomputable section
namespace PC3461.Evans.Symbol

open Function2 in
def B0 (i j l : Idx) : Function2 :=
  match min i.val j.val, max i.val j.val, l.val with
  | 0,0,0 => rat (25) 38 * (r^2*(3*m^2 - 1)*(5*r + 14)) * ix * ix
  | 0,1,0 => rat (1) 2 * (r*(3*m^2 - 1)*(25*r^2 + 70*r + 98)) * ix * ix
  | 0,2,1 => rat (75) 19 * (m*r^2) * ix
  | 0,2,2 => rat (3) 1 * (m*r*(5*r + 14)) * ix
  | 0,2,4 => rat (-3) 2 * (m*r*(5*r + 14)) * ix
  | 0,3,0 => rat (1) 4 * (m*r*(3*m^2 - 1)*(25*r^2 + 70*r + 98)) * ix * ix
  | 0,3,3 => rat (-3) 2 * (m*r*(m - 1)*(m + 1)*(5*r + 14)) * ix
  | 1,1,0 => rat (1) 10 * (r*(3*m^2 - 1)*(125*r^2 + 350*r - 686)) * ix * ix
  | 1,2,1 => rat (3) 1 * (m*r*(5*r + 14)) * ix
  | 1,2,2 => rat (3) 25 * (m*(125*r^2 + 350*r + 1176)) * ix
  | 1,2,4 => rat (-3) 50 * (m*(125*r^2 + 350*r + 1176)) * ix
  | 1,3,0 => rat (1) 20 * (m*r*(3*m^2 - 1)*(125*r^2 + 350*r - 686)) * ix * ix
  | 1,3,3 => rat (-3) 50 * (m*(m - 1)*(m + 1)*(125*r^2 + 350*r + 1176)) * ix
  | 2,2,0 => rat (1) 8 * (r*(3*m^2 - 1)) * iv
  | 2,2,3 => rat (-3) 10 * ((2*m^2 - 1)*(5*r + 7)) * iv
  | 2,3,1 => rat (3) 2 * (m^2*r*(5*r + 14)) * ix
  | 2,3,2 => rat (3) 50 * (m^2*(125*r^2 + 350*r + 1176)) * ix
  | 2,3,4 => rat (-3) 100 * (250*m^2*r^2 + 700*m^2*r + 1421*m^2 - 125*r^2 - 350*r - 245) * ix
  | 2,4,0 => rat (3) 4 * (m*(5*r + 7)) * ir * ia
  | 3,3,0 => rat (1) 40 * (r*(3*m^2 - 1)*(-931*m^2 + 125*r^2 + 350*r + 245)) * ix * ix
  | 3,3,3 => rat (-2793) 50 * (m^2*(m - 1)*(m + 1)) * ix
  | 4,4,0 => rat (95) 8 * (3*m^2 - 1) * ir * ia * ia
  | _,_,_ => 0

open Function2 in
def B1 (i j l : Idx) : Function2 :=
  match min i.val j.val, max i.val j.val, l.val with
  | 0,0,1 => rat (25) 19 * (r^2*(3*m^2 - 1)) * ix
  | 0,0,2 => rat (1) 1 * (r*(3*m^2 - 1)*(5*r + 14)) * ix
  | 0,1,1 => rat (1) 2 * (r*(3*m^2 - 1)*(5*r + 14)) * ix
  | 0,1,2 => rat (1) 50 * ((3*m^2 - 1)*(125*r^2 + 350*r + 1176)) * ix
  | 0,2,3 => rat (3) 20 * (m*(5*r + 7))
  | 0,3,1 => rat (1) 4 * (m*r*(3*m^2 - 1)*(5*r + 14)) * ix
  | 0,3,2 => rat (1) 100 * (m*(3*m^2 - 1)*(125*r^2 + 350*r + 1176)) * ix
  | 0,3,4 => rat (-3) 20 * (m*(m - 1)*(m + 1)*(5*r + 7))
  | 0,4,0 => rat (1) 8 * ((3*m^2 - 1)*(5*r + 7)) * ir * ia
  | _,_,_ => 0

theorem B0_symm (i j l : Idx) : B0 i j l = B0 j i l := by
  unfold B0
  rw [min_comm i.val, max_comm i.val]

theorem B1_symm (i j l : Idx) : B1 i j l = B1 j i l := by
  unfold B1
  rw [min_comm i.val, max_comm i.val]

/-- A symmetric ordering of the radial product term. -/
def B2 (i j l : Idx) := extraCoef (min i j) (max i j) l

theorem B2_symm (i j l : Idx) : B2 i j l = B2 j i l := by
  unfold B2
  rw [min_comm i j, max_comm i j]

#print axioms B0_symm
#print axioms B1_symm
#print axioms B2_symm
end PC3461.Evans.Symbol
