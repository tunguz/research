import Turns.ReversalMixedAuxSolutionRowMap

/-! # Substitution into the full graded determinant on one active phase -/
noncomputable section
namespace Turns.ReversalMixed.Axis
open PowerSeries Turns.Reversal.ProjectionMoments
open Turns.RepeatDegree Projection.Jet
open Input.Formula Pole.Explicit
variable {R S : Type*} [CommRing R] [CommRing S]

theorem specialize (A : Input S) (f : Phases S →+* R)
    (y t η B l P Q v u : R)
    (ha : scalar f A.a₀ = 0) (hr : scalar f A.ρ = 0) (hm : scalar f A.M = 1)
    (hb : scalar f A.B = B) (hl : scalar f A.ℓ = t*l)
    (hp : scalar f A.p = η*P) (he : scalar f A.E = η) (hq : scalar f A.q = η*Q)
    (hv : f (V 0) = v) (hu : f (W 0) = u)
    (hv₁ : f (V 1) = 1) (hu₁ : f (W 1) = 1)
    (hv₂ : f (V 2) = 1) (hu₂ : f (W 2) = 1) :
    Input.Formula.value A f y t = tensor y (t*η) B (t*l) P Q v u := by
  have hH (i : Fin 3) :
      Input.Formula.H A f y t i = activeH y (t*η) P (f (V i)) (f (W i)) := by
    simp only [Input.Formula.H,L,activeH,Input.S,Input.w,map_add,map_sub,map_mul,
      map_pow,scalar_const,map_one,map_ofNat,ha,hr,hm,hp,he]
    ring
  have hF (i : Fin 3) :
      F A f y t i = activeF y (t*η) B (t*l) P Q (f (V i)) (f (W i)) := by
    simp only [F,L,activeF,Input.S,Input.w,map_add,map_sub,map_mul,
      map_pow,scalar_const,map_one,map_ofNat,ha,hr,hm,hp,hb,hl,hq,he]
    ring
  have hP (i j : Fin 3) :
      pairTerm A f y t i j = t*η*y^2 * ReversalMixed.channel (f (V i)) (f (W i)) (f (V j)) (f (W j)) := by
    simp only [pairTerm,Input.pair_identity,map_mul,map_pow,map_sub,map_add,
      scalar_const,map_one,he,ha,ReversalMixed.channel]
    ring
  have hi : activeH y (t*η) P 1 1 = inactiveH y (t*η) P := by
    unfold activeH inactiveH; ring
  have hf : activeF y (t*η) B (t*l) P Q 1 1 = inactiveF y (t*η) (t*l) P Q := by
    unfold activeF inactiveF; ring
  simp only [Input.Formula.value,delta,hH,hF,hP,hv,hu,hv₁,hu₁,hv₂,hu₂,hi,hf,tensor,ReversalMixed.projected]
  ring

theorem reduced_value (D : Input (Scale.Base R)⟦X⟧) :
    twice (lower R) (Pole.graded D) = Input.Formula.value D (reduced R) X (C X) := by
  have hx : twice (lower R) X = X := PowerSeries.map_X _
  have hc : twice (lower R) (C X) = C X := by simp [twice,sm]
  simp only [Pole.graded,Input.Formula.value,delta,pairTerm,Input.Formula.H,F,L,
    map_add,map_sub,map_mul,map_pow,map_one,hx,hc,reduced,RingHom.comp_apply]

abbrev rawInput (B P Q : R) :=
  family 1 (C (C B)) 0 (C X) (X*C (C P)) X (X*C (C Q))

set_option maxHeartbeats 800000 in
theorem reduced_tensor (B P Q : R) :
    twice (lower R⟦X⟧⟦X⟧) (Pole.graded (rawInput B P Q)) = rawTensor B P Q := by
  rw [reduced_value,rawTensor]
  apply specialize
  all_goals simp [reduced_V,reduced_W,Turns.Reversal.ProjectionMoments.axis,reduced_scalar,rawInput,family,val,
    phi, Scale.cc,mul_comm]

end Turns.ReversalMixed.Axis
