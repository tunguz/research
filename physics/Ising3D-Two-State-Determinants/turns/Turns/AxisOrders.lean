import Turns.AxisElimination

/-!
# Distinct orders of the axis exponents

The triple of pair multiplicities can be permuted freely with uniform signs.
With mixed signs only the two axes with the same sign can be exchanged.
-/

namespace Turns.Axis

/-- All orders of a representative tuple, with the triangle exponent fixed. -/
def orders (b : Pattern) (u v w h : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  match b with
  | .uniform => {(u,v,w,h), (u,w,v,h), (v,u,w,h), (w,u,v,h), (v,w,u,h), (w,v,u,h)}
  | .mixed => {(u,v,w,h), (u,w,v,h)}

/-- Expansion of a symmetric orbit with one contribution per distinct tuple. -/
def distinctSum {K : Type*} [AddCommMonoid K] (b : Pattern) (F : ℕ → ℕ → ℕ → ℕ → K)
    (u v w h : ℕ) : K :=
  match b with
  | .uniform =>
    if u = v then
      if v = w then F u v w h
      else F u v w h + F u w v h + F w u v h
    else if v = w then F u v w h + F v u w h + F w v u h
    else F u v w h + F u w v h + F v u w h + F w u v h + F v w u h + F w v u h
  | .mixed =>
    if v = w then F u v w h else F u v w h + F u w v h

/-- The set of orders removes exactly the repetitions in the orbit expansion. -/
theorem sum_orders {K : Type*} [AddCommMonoid K] (b : Pattern) (F : ℕ → ℕ → ℕ → ℕ → K)
    (u v w h : ℕ) (hu : b = .uniform → v ≤ u) (hv : w ≤ v) :
    (∑ t ∈ orders b u v w h, F t.1 t.2.1 t.2.2.1 t.2.2.2) = distinctSum b F u v w h := by
  cases b with
  | uniform =>
    specialize hu rfl
    obtain rfl | huv := eq_or_ne u v
    · obtain rfl | huw := eq_or_ne u w
      · simp [orders, distinctSum]
      · simp [orders, distinctSum, huw, Ne.symm huw, add_comm, add_left_comm]
    · obtain rfl | hvw := eq_or_ne v w
      · simp [orders, distinctSum, huv, Ne.symm huv, add_comm, add_left_comm]
      · have huw : u ≠ w := by omega
        simp [orders, distinctSum, huv, Ne.symm huv, hvw, Ne.symm hvw, huw, Ne.symm huw, add_assoc]
  | mixed =>
    obtain rfl | hvw := eq_or_ne v w
    · simp [orders, distinctSum]
    · simp [orders, distinctSum, hvw]

end Turns.Axis
