import Turns.CycleTransform

/-! Power series of phase polynomials for the one-unit cyclic expansion. -/
noncomputable section
namespace Turns.CycleSeries
open CyclicAlgebra PowerSeries

abbrev Label := Axis ⊕ Axis
abbrev S (R : Type*) [CommRing R] := (Walk.Laurent R)⟦X⟧

variable {R : Type*} [CommRing R]

def lift (R : Type*) [CommRing R] : R →+* S R :=
  PowerSeries.C.comp (algebraMap R (Walk.Laurent R))

def phase (R : Type*) [CommRing R] (r : Walk.Ray) : S R :=
  X * C (AddMonoidAlgebra.single (Walk.step r) 1)

def rayRun (a : R) (r : Walk.Ray) : S R :=
  phase R r * invOfUnit (1 - phase R r * lift R a) 1

def runs (a : R) (i : Axis) : S R := rayRun a (i,true) + rayRun a (i,false)

def g (δ h : R) : Label → S R :=
  Sum.elim (fun i => 1 + runs 1 i) (fun i => runs δ i - lift R h)

def rule (δ a b u v c d : R) : Walk.Blocks R :=
  Walk.rule !![1 + a,0;0,δ + c] !![a,0;0,c]
    (Walk.cyclicTurns !![b,u;v,d] !![b,-u;-v,d])

def pointed (δ h : R) (A : Full R) (n : ℕ) : S R :=
  let B := (lift R).mapMatrix A
  (Matrix.diagonal (fun i => d⁄dX (g δ h i)) * B *
    (Matrix.diagonal (g δ h) * B)^n).trace

end Turns.CycleSeries
