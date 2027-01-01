import PerDoubleBond
import PerZmod

/-!
# Doubling the cubic torus

After three binary lifts, one for each coordinate seam, a vertex is an
original site and three sheet bits. The equivalence below conjugates the
lifted positive steps to the forward steps of the larger torus.
-/
noncomputable section
namespace Ising3D.Per
open ConstructiveQFT.Model.Ising3D.ScalingLimit DSS

abbrev Eight (n : ℕ) := ((T n × Bool) × Bool) × Bool

private def bits (n : ℕ) : Eight n ≃ T n × (Fin 3 → Bool) where
  toFun p := (p.1.1.1, ![p.1.1.2, p.1.2, p.2])
  invFun q := (((q.1, q.2 0), q.2 1), q.2 2)
  left_inv _ := rfl
  right_inv q := Prod.ext rfl (by funext i; fin_cases i <;> rfl)

private theorem bits_apply (n : ℕ) (p : Eight n) :
    bits n p = (p.1.1.1, ![p.1.1.2, p.1.2, p.2]) := rfl

def reassemble (n : ℕ) [NeZero n] : Eight n ≃ T (2*n) :=
  (bits n).trans
    ((Equiv.arrowProdEquivProdArrow (Fin 3) (fun _ => ZMod n) (fun _ => Bool)).symm.trans
      (Equiv.piCongrRight fun _ => zsplit n))

variable (n : ℕ) [NeZero n]

def seamA (x : T n) (i : Fin 3) : Bool :=
  if i = 0 then flipBit n (x 0) else false

def seamB (x : T n × Bool) (i : Fin 3) : Bool :=
  if i = 1 then flipBit n (x.1 1) else false

def seamC (x : (T n × Bool) × Bool) (i : Fin 3) : Bool :=
  if i = 2 then flipBit n (x.1.1 2) else false

def eightShift : Eight n → Fin 3 → Eight n :=
  liftShift (liftShift (liftShift (forward n) (seamA n)) (seamB n)) (seamC n)

theorem reassemble_step (p : Eight n) (i : Fin 3) :
    reassemble n (eightShift n p i) = forward (2*n) (reassemble n p) i := by
  funext j
  fin_cases i <;> fin_cases j <;>
    simp [reassemble, eightShift, liftShift, bits_apply, forward,
          seamA, seamB, seamC, zsplit_step]

end Ising3D.Per
