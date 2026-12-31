import Turns.ReversalStraightResonanceWeight
import Turns.ReversalStraightExtraction

/-!
# Marked logarithm terms of the frozen tensor

There are three independent series variables. Z records total marked cost,
W records parameter weight and τ records the numerator order at x=1.
The power series are nested in that order from outside to inside.
No specialization of an active reciprocal to zero is made until after
the frozen tensor has been written as a polynomial in the reciprocal.
-/

noncomputable section
namespace Turns.Reversal.Straight.Tensor.Resonance
open PowerSeries
open Turns.Reversal.Straight.Axis
variable {K : Type*} [Field K]

abbrev Grid (K : Type*) [Field K] := K⟦X⟧⟦X⟧

/-- A passive partner retains an arbitrary unit straight factor; an active
partner retains an arbitrary value of its phase reciprocal. -/
inductive Probe (K : Type*) [Field K] where
  | pass (L : (Grid K)ˣ)
  | act (z : K)

def Probe.station (p : Probe K) : Axis (Grid K) :=
  match p with
  | .pass L => .pass (L : Grid K)
  | .act z => .act (C (C z))

def Probe.recip (p : Probe K) : Grid K :=
  match p with
  | .pass L => ↑(L⁻¹)
  | .act _ => 1

def Probe.offset (p : Probe K) : K :=
  match p with
  | .pass _ => 0
  | .act z => 1-z

theorem Probe.cancel (p : Probe K) : ray p.station * p.recip = 1 := by
  cases p <;> simp [station,recip,ray]

theorem Probe.jump (p : Probe K) :
    jump p.station = -C (C p.offset) := by
  cases p <;> simp [station,offset,Resonance.jump]

def scale (a : K) (w : ℕ) : Grid K := C (C a)*X^w

def singleWedge (j : ℕ) (x : Point K) (L : Grid K) (p q : Probe K) : Grid K :=
  coeff (2*j)
    ((rawOne X (C (C X)) (C L) (C (scale (x 0) 2)) (C (scale (x 1) 2))
      (C (scale (x 2) 2)) (C (scale (x 3) 1)) (C (scale (x 4) 1))
      (lift p.station) (lift q.station) * C (p.recip*q.recip))^j)

def pairWedge (j : ℕ) (x : Point K) (L M : Grid K) (p : Probe K) : Grid K :=
  coeff (4*j)
    ((rawTwo X (C (C X)) (C L) (C M) (C (scale (x 2) 2))
      (C (scale (x 3) 1)) (C (scale (x 4) 1))
      (lift p.station) * C p.recip)^j)

theorem singleWedge_eq (j : ℕ) (x : Point K) (L : Grid K) (p q : Probe K) :
    singleWedge j x L p q = C (C ((x 0-(p.offset+q.offset)*x 1)^j)) * X^(2*j) := by
  rw [singleWedge,mul_pow,← map_pow,coeff_mul_C,power_one,← mul_pow]
  have hc (a : Grid K) :
      a*ray p.station*ray q.station*(p.recip*q.recip) = a := by
    rw [show a*ray p.station*ray q.station*(p.recip*q.recip) =
      a*(ray p.station*p.recip)*(ray q.station*q.recip) by ring,p.cancel,q.cancel,mul_one,mul_one]
  rw [hc,p.jump,q.jump,pow_mul,map_pow,map_pow,← mul_pow]
  congr 1
  simp only [scale,map_sub,map_mul,map_add]
  ring

theorem pairWedge_eq (j : ℕ) (x : Point K) (L M : Grid K) (p : Probe K) :
    pairWedge j x L M p = (-1)^j * weighted (x 2) (x 3)^(2*j) := by
  rw [pairWedge,mul_pow,← map_pow,coeff_mul_C,power_two,← mul_pow,mul_assoc,p.cancel,mul_one,
    pow_mul,← mul_pow,neg_one_mul]
  have hh : scale (x 2) 2 + scale (x 3) 1 * C X = weighted (x 2) (x 3) := by
    rw [weighted,scale,scale,map_mul]
    ring
  rw [hh]

end Turns.Reversal.Straight.Tensor.Resonance
