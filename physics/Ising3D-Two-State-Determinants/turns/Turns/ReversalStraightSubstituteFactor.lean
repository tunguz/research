import Turns.ReversalStraightSubstituteFreeze

/-! # The straight determinant at zero radial variable -/
noncomputable section
namespace Turns.Reversal.Straight.Mark.Data

open Tensor
variable {R : Type*} [CommRing R] (d : Data R) (n : ℕ) (i j : Fin 3)

def choice (i : Fin 3) := if d.active i then some (d.z i) else none

def cutoff (i : Fin 3) : Rep R := if d.active i then C (d.v i)*C (d.u i) else 1

theorem g0 (hn : 0 < n) : freeze R (geo n (d.actStep i)) = 1 := by
  apply geo_zero hn
  simp [actStep,state]

theorem g1 (hn : 0 < n) : freeze R (geo n (d.restStep i)) = 1 := by
  apply geo_zero hn
  simp [restStep,state]

theorem freeze_h (hn : 0 < n) :
    freeze R (d.hTerm n i) =
      (1+param 0*C d.x*Frozen.pole i (d.choice i))*d.cutoff i := by
  cases hi : d.active i
  · simp [hTerm,hi,state,normal,choice,Frozen.pole,cutoff,add_mul,axis_cancel]
  · simp [hTerm,hi,state,normal,choice,Frozen.pole,cutoff,d.g0 n i hn,H,site]

theorem v_relation (hv : (1 - d.v i) * d.z i = 1) :
    C (d.v i) * C (d.z i) = C (d.z i) - 1 := by
  have hc : d.v i * d.z i = d.z i-1 := by linear_combination -hv
  simpa only [map_mul,map_sub,map_one,embed_eq] using congrArg (embed R) hc

private theorem shift_eq (z : R) : C (z - 1) = C z - 1 := by
  rw [←embed_eq,←embed_eq,map_sub,map_one]

private theorem ua (b q v z u : R) (h : v*z=z-1) :
    -(b*v+(0-2*q)+(q-0)*(v-2)^2*z-2*q)*u =
      (-b-q*(z-1))*(v*u) := by
  linear_combination q*u*(4-v)*h

theorem freeze_u (hn : 0 < n) (hv : (1-d.v i)*d.z i = 1) :
    freeze R (d.uTerm n i) =
      ((param 3*tau+param 2*C d.x)*Frozen.pole i (d.choice i) -
       param 3 - param 4*C (Frozen.shift (d.choice i)))*d.cutoff i := by
  cases hi : d.active i
  · have hz : C (0 : R) = 0 := map_zero (embed R)
    simp [uTerm,hi,state,normal,choice,Frozen.pole,cutoff,Frozen.shift,hz]
    linear_combination -param 3 * (axis_cancel (K:=R) i)
  · simp [uTerm,hi,state,normal,choice,Frozen.pole,cutoff,d.g0 n i hn,Tensor.U,site,
      Tensor.phase,Frozen.shift,shift_eq,map_ofNat]
    simpa only [sub_zero,zero_sub,mul_assoc,neg_sub] using ua (param 3) (param 4)
      (C (d.v i)) (C (d.z i)) (C (d.u i)) (d.v_relation i hv)

set_option maxHeartbeats 600000 in
theorem freeze_pair (hn : 0 < n) (hv : ∀ i, (1-d.v i)*d.z i = 1) :
    freeze R (d.pairTerm n i j) =
      (param 1*C d.x*(Frozen.pole i (d.choice i)*C (Frozen.shift (d.choice j))+
        Frozen.pole j (d.choice j)*C (Frozen.shift (d.choice i)))) *
        d.cutoff i*d.cutoff j := by
  have hz : C (0 : R) = 0 := map_zero (embed R)
  cases hi : d.active i <;> cases hj : d.active j <;>
    simp [pairTerm,hi,hj,state,normal,choice,Frozen.pole,cutoff,
      d.g0 n i hn,d.g0 n j hn,d.g1 n i hn,d.g1 n j hn,cross,site,Frozen.shift,shift_eq,hz]
  · rw [←d.v_relation j (hv j)]; ring
  · rw [←d.v_relation i (hv i)]; ring

theorem freeze_det (hn : 0 < n) (hv : ∀ i, (1-d.v i)*d.z i = 1) :
    freeze R (d.determinant n) =
      (∏ i, d.cutoff i) * Frozen.frozen d.x (d.choice 0) (d.choice 1) (d.choice 2) := by
  simp only [determinant,tri,map_add,map_sub,map_mul,map_ofNat,
    fun i => d.freeze_h n i hn,fun i => d.freeze_u n i hn (hv i),
    fun i j => d.freeze_pair n i j hn hv]
  rw [Fin.prod_univ_three]
  unfold Frozen.frozen Resonance.core
  simp only [tri]
  ring

end Turns.Reversal.Straight.Mark.Data
