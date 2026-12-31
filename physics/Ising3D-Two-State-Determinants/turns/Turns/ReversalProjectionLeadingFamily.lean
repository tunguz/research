import Turns.ReversalProjectionRowMatch
import Turns.ReversalPolesLeading

/-!
# Exact reduction to the single unprojected row identity

For a repeated chart the power-series rows come from the graded
determinant itself. All components of LeadingFamily other than the
trace identity follow from the tensor calculation.
-/
noncomputable section
namespace Turns.ReversalMixed
open Reversal.Poles Projection

variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K] {c : ℚ}

def Raw.TraceIdentity (v M B P E Q : integers K) : Prop :=
  Mixed.traceIdentity (integers K).subtype M B P E Q
    (fun i => Raw.normalized v M B P E Q (i.1,i.2.2,i.2.1))

def LeadingFamily.ofTraceIdentity {x : RepeatScaled c K} {χ P E Q v : integers K}
    (hv : 2*v = 1) (hp : p x = χ*P) (he : x.E = χ*E) (hq : q x = χ*Q)
    (ht : Raw.TraceIdentity v x.M x.B P E Q) : LeadingFamily x χ P E Q where
  expansion i m := Mixed.row (x.M:K) x.B P E Q m (i.1,i.2.2,i.2.1)
  j i m := Mixed.liftRow (integers K).subtype x.M x.B P E Q m (i.1,i.2.2,i.2.1)
  actual _ _ := rfl
  half := v
  half_eq := hv
  first_coord := hp
  second_coord := he
  third_coord := hq
  denominator _ m hm := Mixed.row_local _ _ _ _ _ m hm _
  euler _ m _ := Mixed.liftRow_map _ _ _ _ _ _ m _
  divided i := Mixed.liftRow_divided (integers K).subtype (integers K).subtype_injective
    x.M x.B P E Q (fun a => Raw.normalized v x.M x.B P E Q (a.1,a.2.2,a.2.1))
    ht (i.1,i.2.2,i.2.1)
  order _ m hm ho := Mixed.row_zero (integers K).subtype x.M x.B P E Q _ m hm ho
  linear := Mixed.linear _ _ _ _ _
  square := Mixed.square _ _ _ _ _

theorem LeadingInput.ofTraceIdentity {x : RepeatScaled c K} {v : integers K}
    (hv : 2*v = 1) (ht : ∀ P E Q, Raw.TraceIdentity v x.M x.B P E Q) :
    LeadingInput x := by
  intro _ χ P E Q _ _ hp he hq _
  exact ⟨LeadingFamily.ofTraceIdentity hv hp he hq (ht P E Q)⟩

end Turns.ReversalMixed
