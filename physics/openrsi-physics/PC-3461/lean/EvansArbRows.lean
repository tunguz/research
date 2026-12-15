import EvansArbData

/- Integer majorants for the monomials 1, 1/k, k, w/k, w and w² in millionths.
The two row tests cover all 680 rows of the degree 1 through 17 matrices. -/
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
namespace PC3461.Evans.Arb

def unitCap : Fin 6 → ℕ := ![1000000, 1017000000, 1000, 2461000, 2422, 6]

def units : Row → ℕ
  | [] => 0
  | a :: tail => a.num.natAbs * unitCap a.kind + units tail

theorem inner_pos : ∀ i, 0 < innerDen i := by decide +kernel
theorem outer_pos : ∀ i, 0 < outerDen i := by decide +kernel

theorem inner_rows : ∀ i j, units (inner i j) * 10^6 ≤ innerCap i * innerDen i := by
  decide +kernel

theorem outer_rows : ∀ i j, units (outer i j) * 10^6 ≤ outerCap i * outerDen i := by
  decide +kernel

#print axioms inner_pos
#print axioms outer_pos
#print axioms inner_rows
#print axioms outer_rows
end PC3461.Evans.Arb
