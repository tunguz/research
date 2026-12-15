import EvansUnscaleGauge
/-! The extra radial zeros required by the simple pole of the time coframe. -/
set_option autoImplicit false
noncomputable section
namespace PC3461.Evans.Future

def order (a : Fin 10) : ℕ := if a = 0 then 2 else if a.val < 4 then 1 else 0

theorem order_le (i : Fin 10) : order i ≤ 2 := by unfold order; split_ifs <;> decide

#print axioms order_le
end PC3461.Evans.Future
