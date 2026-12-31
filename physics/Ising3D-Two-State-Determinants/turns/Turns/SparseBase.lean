import Turns.AxisElimination

/-! # Integer terms in the six variables of the axis elimination -/

namespace Turns.Sparse

open MvPolynomial

abbrev Term := (Axis.Var → ℕ) × ℤ
abbrev Poly := List Term

noncomputable def evTerm (t : Term) : Axis.Poly :=
  (t.2 : Axis.Poly) * X .a ^ t.1 .a * X .x ^ t.1 .x * X .y ^ t.1 .y *
    X .z ^ t.1 .z * X .d ^ t.1 .d * X .H ^ t.1 .H

noncomputable def ev : Poly → Axis.Poly
  | [] => 0
  | t :: r => evTerm t + ev r

theorem evTerm_mul (u v : Term) :
    evTerm (fun i => u.1 i + v.1 i, u.2 * v.2) = evTerm u * evTerm v := by
  simp only [evTerm, pow_add, Int.cast_mul]
  ac_rfl

theorem ev_append (p q : Poly) : ev (p ++ q) = ev p + ev q := by
  induction p with
  | nil => simp [ev]
  | cons t p ih => simp [ev, ih, add_assoc]

theorem ev_singleton (t : Term) : ev [t] = evTerm t := by
  simp [ev]

end Turns.Sparse
