import Turns.CycleResidueCompare9

/-! # Certified sixth and divided eighteenth polynomial rows -/

namespace Turns.CycleRow.ModNine
open MvPolynomial (X)
open CycleFinite (rows)
open Residue (row)

private theorem rep_diff {B w : ℕ} {p : ZPoly}
    (hp : Rep B w 6 (packRow B w 18) (red9 p)) :
    Rep B w 6 (diff B w) (red9 (twisted ZPoly X - base ^ 3 - 3 * p)) := by
  have ht : Rep B w 6 (trace B w) (twisted Poly X) := rep_trace B w
  have hb := rep_base B w
  rw [map_sub, map_sub, red9_twisted, map_pow, map_mul, map_ofNat,
      sub_eq_add_neg, sub_eq_add_neg, pow_succ, pow_two,
      show 3 * red9 p = red9 p + red9 p + red9 p by ring]
  exact (ht.plus ((hb.times hb).times hb).neg).plus ((hp.plus hp).plus hp).neg

theorem witness :
    ∃ p : ZPoly, reduce p = rows 18 ∧ red9 (twisted ZPoly X - base ^ 3 - 3 * p) = 0 := by
  obtain ⟨p,hp,hr⟩ := valid_lift 7 48
  have h := checked
  rw [check, Bool.and_eq_true, Nat.blt_eq] at h
  exact ⟨p,hp,Valid.vanish (rep_diff (p := p) (B := 7) (w := 48) hr)
    (by decide) (by decide) h.1 h.2⟩

theorem rows_of_orbit {U : ZPoly}
    (ho : 9 ∣ T 18 - polynomialLift (twisted ZPoly X))
    (hU : 3 * U = T 18 - T 6 ^ 3) :
    row rows 6 ^ 3 = reduce (T 6) ∧ row rows 18 ^ 3 = reduce U := by
  obtain ⟨p,hp,hc⟩ := witness
  obtain ⟨h6,h18⟩ := divided_of_nine ho hc hU
  rw [hp] at h18
  have hb : row rows 6 = reduce base := by
    simp [row, reduce, Residue.remainder₆, base]
  rw [hb]
  exact ⟨h6,h18⟩

end Turns.CycleRow.ModNine
