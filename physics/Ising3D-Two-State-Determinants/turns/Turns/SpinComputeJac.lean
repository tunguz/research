import Turns.SpinComputeRows
import Turns.LiftSpecialization

/-!
# Integral spinor rows and their Jacobian in characteristic 37

Only the four coordinates a, m, p and q are used here. The auxiliary
coordinates of the elimination ring do not occur in the spinor rows.
For a differentiated monomial use the exponent times the reduced power,
so the evaluator also works when a coordinate is zero.
-/

namespace Turns.SpinCompute

open MvPolynomial

noncomputable def integralTerm (t : Sparse.Term) : MvPolynomial (Fin 4) ℤ :=
  (t.2 : MvPolynomial (Fin 4) ℤ) * X 0 ^ (t.1 .a) * X 1 ^ (t.1 .x) *
    X 2 ^ (t.1 .y) * X 3 ^ (t.1 .z)

noncomputable def integral : Sparse.Poly → MvPolynomial (Fin 4) ℤ
  | [] => 0
  | t :: ts => integralTerm t + integral ts

def integralAt (x : Fin 4 → ZMod 37) : Sparse.Poly → ZMod 37
  | [] => 0
  | t :: ts => (t.2 : ZMod 37) * x 0 ^ (t.1 .a) * x 1 ^ (t.1 .x) *
      x 2 ^ (t.1 .y) * x 3 ^ (t.1 .z) + integralAt x ts

private def dmon (x : ZMod 37) (n : ℕ) : ZMod 37 := n * x ^ (n - 1)

private def partialTerm (x : Fin 4 → ZMod 37) (i : Fin 4) (t : Sparse.Term) : ZMod 37 :=
  let a := t.1 .a
  let m := t.1 .x
  let p := t.1 .y
  let q := t.1 .z
  let c := (t.2 : ZMod 37)
  match i with
  | 0 => c * dmon (x 0) a * x 1 ^ m * x 2 ^ p * x 3 ^ q
  | 1 => c * x 0 ^ a * dmon (x 1) m * x 2 ^ p * x 3 ^ q
  | 2 => c * x 0 ^ a * x 1 ^ m * dmon (x 2) p * x 3 ^ q
  | 3 => c * x 0 ^ a * x 1 ^ m * x 2 ^ p * dmon (x 3) q

def partialAt (x : Fin 4 → ZMod 37) (i : Fin 4) : Sparse.Poly → ZMod 37
  | [] => 0
  | t :: ts => partialTerm x i t + partialAt x i ts

theorem integral_aeval (x : Fin 4 → ZMod 37) (ts : Sparse.Poly) :
    aeval x (integral ts) = integralAt x ts := by
  induction ts with
  | nil => simp [integral, integralAt]
  | cons t ts ih => simp [integral, integralAt, integralTerm, ih]

private theorem partialTerm_aeval (x : Fin 4 → ZMod 37) (i : Fin 4) (t : Sparse.Term) :
    aeval x (pderiv i (integralTerm t)) = partialTerm x i t := by
  fin_cases i <;> simp [partialTerm, dmon, integralTerm,
    pderiv_X, Derivation.map_intCast] <;> ac_rfl

theorem partial_aeval (x : Fin 4 → ZMod 37) (i : Fin 4) (ts : Sparse.Poly) :
    aeval x (pderiv i (integral ts)) = partialAt x i ts := by
  induction ts with
  | nil => simp [integral, partialAt]
  | cons t ts ih => rw [integral, partialAt, map_add, map_add, ih, partialTerm_aeval]

end Turns.SpinCompute
