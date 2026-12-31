import Turns.CycleResidueTrace9
import Turns.CycleResidueLift9

/-!
# Kernel check of the sixth-order comparison modulo nine

The terms represent homogeneous polynomials of weight six. The comparison
computes the ordinary trace and both projected traces before subtracting
the cube of the sixth-row polynomial and three times the proposed
eighteenth-row polynomial. Every coefficient must be divisible by nine.
-/
namespace Turns.CycleRow.ModNine

def packBase (B w : ℕ) : Slot :=
  plus (d B w) (plus (plus (times (x B w) (x B w)) (neg (times (y B w) (y B w))))
    (neg (times (c B w) (plus (x B w) (y B w)))))

theorem rep_base (B w : ℕ) : Rep B w 2 (packBase B w) (red9 base) := by
  have hx := rep_x B w
  have hy := rep_y B w
  simp only [red9,base,map_add,map_neg,map_mul,MvPolynomial.map_X,
    sub_eq_add_neg, pow_two]
  exact (rep_d B w).plus (((hx.times hx).plus (hy.times hy).neg).plus
    ((rep_c B w).times (hx.plus hy)).neg)

noncomputable def diff (B w : ℕ) : Slot :=
  let p := packBase B w
  let q := packRow B w 18
  plus (plus (trace B w) (neg (times (times p p) p))) (neg (plus (plus q q) q))

noncomputable def check (B w k : ℕ) : Bool :=
  let t := diff B w
  Nat.blt t.2 (2 ^ w) && maskCheck w k t.1

set_option maxHeartbeats 0 in
set_option maxRecDepth 4000 in
theorem checked : check 7 48 13 = true := by
  decide +kernel

end Turns.CycleRow.ModNine
