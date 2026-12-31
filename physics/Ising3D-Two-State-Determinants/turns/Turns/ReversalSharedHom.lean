import Turns.ReversalFirstTableHigher

/-!
# Homogenization of the shared-chart input rows

We check the integer degree identity and useful size bounds directly on
the packed lists. The homogeneous chart is then recovered term by term
from a polynomial identity with u = 1.
-/
noncomputable section
namespace Turns.Reversal.Shared
open Ux (Mon)
set_option maxRecDepth 200000
set_option maxHeartbeats 100000000
set_option Elab.async false

def shape (k : ℕ) (m : Mon) : Bool :=
  decide (2*m.e + m.r + 2*edeg k m + 2*m.i = 2*k + 4 + m.t) &&
  decide (m.c.natAbs ≤ 2^110) && decide (m.e ≤ 36) && decide (m.r ≤ 36) &&
  decide (m.i ≤ 36) && decide (edeg k m ≤ 36) && decide (2*m.i ≤ 36)

def rowShape (k : ℕ) : Bool :=
  (Ub.raw k).all (shape k) && decide ((Ub.raw k).length ≤ 50000)

private theorem shape0 : rowShape 0 = true := by decide +kernel
private theorem shape1 : rowShape 1 = true := by decide +kernel
private theorem shape2 : rowShape 2 = true := by decide +kernel
private theorem shape3 : rowShape 3 = true := by decide +kernel
private theorem shape4 : rowShape 4 = true := by decide +kernel
private theorem shape5 : rowShape 5 = true := by decide +kernel
private theorem shape6 : rowShape 6 = true := by decide +kernel
private theorem shape7 : rowShape 7 = true := by decide +kernel
private theorem shape8 : rowShape 8 = true := by decide +kernel
private theorem shape9 : rowShape 9 = true := by decide +kernel
private theorem shape10 : rowShape 10 = true := by decide +kernel
private theorem shape11 : rowShape 11 = true := by decide +kernel
private theorem shape12 : rowShape 12 = true := by decide +kernel
private theorem shape13 : rowShape 13 = true := by decide +kernel
private theorem shape14 : rowShape 14 = true := by decide +kernel
private theorem shape15 : rowShape 15 = true := by decide +kernel
private theorem shape16 : rowShape 16 = true := by decide +kernel

theorem row_shape (k : ℕ) (hk : k ≤ 16) : rowShape k = true := by
  interval_cases k
  · exact shape0
  · exact shape1
  · exact shape2
  · exact shape3
  · exact shape4
  · exact shape5
  · exact shape6
  · exact shape7
  · exact shape8
  · exact shape9
  · exact shape10
  · exact shape11
  · exact shape12
  · exact shape13
  · exact shape14
  · exact shape15
  · exact shape16

theorem row_length (k : ℕ) (hk : k ≤ 16) : (Ub.raw k).length ≤ 50000 :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp (row_shape k hk)).2

theorem row_bounds (k : ℕ) (hk : k ≤ 16) (m : Mon) (hm : m ∈ Ub.raw k) :
    (2*m.e + m.r + 2*edeg k m + 2*m.i = 2*k + 4 + m.t) ∧
    m.c.natAbs ≤ 2^110 ∧ m.e ≤ 36 ∧ m.r ≤ 36 ∧ m.i ≤ 36 ∧ edeg k m ≤ 36 ∧ 2*m.i ≤ 36 := by
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (row_shape k hk)).1 m hm
  simpa only [shape, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using h

private theorem hom_term {R : Type*} [CommRing R] (θ D E r i : R)
    (k : ℕ) (m : Mon)
    (h : 2*m.e + m.r + 2*edeg k m + 2*m.i = 2*k + 4 + m.t) :
    (m.c : R) * (D * θ^2)^m.e * (θ * r)^m.r * (E * θ^2)^(edeg k m) *
      (θ^2 * (i - 2*E*θ*r))^m.i = θ^(2*k+4) * term θ D E r i k m := by
  calc
    _ = θ ^ (2*m.e + m.r + 2*edeg k m + 2*m.i) *
        ((m.c : R) * D^m.e * r^m.r * E^(edeg k m) * (i - 2*E*θ*r)^m.i) := by
      simp only [mul_pow, pow_add, pow_mul]
      ring
    _ = _ := by
      rw [h, pow_add θ (2*k + 4), term]
      ring

open MvPolynomial in
/-- Recover a single homogeneous identity in the original coordinates. -/
theorem row_hom {k : ℕ} (hk' : k ≤ 16)
    (h : ∀ x r b j : TableRing,
      val 1 x r b (j+2*b*r) (2*k+4) = ((Ub.raw k).map (fun m =>
      (m.c : TableRing) * x^m.e * r^m.r * b^(edeg k m) * j^m.i)).sum) :
    cleared (X 0) (X 1) (X 2) (X 3) (X 4) k := by
  suffices ∀ θ D E r i : TableRing, cleared θ D E r i k from this _ _ _ _ _
  intro θ D E r i
  have e := h (D * θ^2) (θ*r) (E * θ^2) (θ^2 * (i - 2*E*θ*r))
  rw [show θ^2 * (i - 2*E*θ*r) + 2*(E * θ^2)*(θ*r) = θ^2*i by ring] at e
  rw [cleared, e, homEval, ← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro m hm
  exact hom_term θ D E r i k m (row_bounds k hk' m hm).1

/-- Checking the rows at u = 1 and arbitrary x, r, b, j suffices in both charts.
The input is a polynomial identity in the shifted coordinate j = i - 2br. -/
theorem rows_hom
    (h : ∀ k : ℕ, 2 ≤ k → k ≤ 16 → ∀ x r b j : TableRing,
      val 1 x r b (j+2*b*r) (2*k+4) = ((Ub.raw k).map (fun m =>
      (m.c : TableRing) * x^m.e * r^m.r * b^(edeg k m) * j^m.i)).sum) : HigherRows :=
  fun k hk hk' => row_hom hk' (h k hk hk')

end Turns.Reversal.Shared
