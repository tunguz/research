import Turns.ReversalStraightMarkDataBare

/-! # The Laurent representative is the actual straight determinant

An arbitrary evaluation into a commutative ring in which ρ^N vanishes
suffices. Thus the order N of the expansion can be chosen as large as
needed and no convergence claim about geometric inverses is necessary.
-/
noncomputable section
namespace Turns.Reversal.Straight.Mark.Data
open Finset Tensor
variable {K R : Type*} [CommRing K] [CommRing R]
  (d : Data K) (n : ℕ) (φ : Rep K →+* R) (i j : Fin 3)

def evalState : State R :=
  let s := d.state
  ⟨φ s.ρ, φ s.a, φ s.p, φ s.E, φ s.q, φ s.B, φ s.ℓ, φ s.T,
    φ s.r, φ s.d, φ s.e, φ s.c⟩

def evalSite (i : Fin 3) : Site R :=
  let t := d.site n i
  ⟨t.active,φ t.w,φ t.W,φ t.z,φ t.u⟩

def straight (s : State R) (i : Site R) :=
  if i.active then (-s.T+i.w-s.ρ)*i.u else 1+s.r-i.W

def evalDen (i : Fin 3) := straight (d.evalState φ) (d.evalSite n φ i)

structure Correct : Prop where
  inverse : φ (C d.x) * φ (C d.t) = 1
  tau_eq : φ tau = 1-φ (C d.x)
  nilpotent : (φ (param 5))^n = 0
  act : ∀ i, d.active i = true → φ (C (d.v i)) * φ (C (d.u i)) = 1
  phase : ∀ i, d.active i = true → (1-φ (C (d.v i))) * φ (C (d.z i)) = 1

theorem eval_H : φ (H d.state (d.site n i)) = H (d.evalState φ) (d.evalSite n φ i) := by
  simp only [H,phase,excess,evalState,evalSite,apply_ite φ,map_add,map_sub,map_neg,map_mul,map_pow,
    map_one,map_ofNat]
  rfl

theorem eval_U : φ (U d.state (d.site n i)) = U (d.evalState φ) (d.evalSite n φ i) := by
  simp only [U,phase,excess,evalState,evalSite,apply_ite φ,map_add,map_sub,map_neg,map_mul,map_pow,
    map_ofNat]
  rfl

theorem eval_cross : φ (cross d.state (d.site n i) (d.site n j)) =
    cross (d.evalState φ) (d.evalSite n φ i) (d.evalSite n φ j) := by
  simp only [cross,evalState,evalSite,apply_ite φ,map_sub,map_neg,map_mul,map_pow,
    map_one]
  rfl

theorem eval_L : Second.L (φ (C d.x)) (d.evalSite n φ i) = φ (axis i 1) := by
  change 1+φ (C d.x)-φ (d.W i) = _
  rw [W,map_sub,map_add,map_one,sub_sub_cancel]

theorem eval_K (ht : φ tau = 1-φ (C d.x)) :
    φ (d.excessK n i) = Second.K (φ (C d.x)) (φ (C d.t)) (d.evalSite n φ i) := by
  simp only [excessK,Second.K,map_mul,map_add,map_sub,map_pow,map_one,map_ofNat,ht]
  rw [← d.eval_L n φ i]
  change _ * _ * (d.evalSite n φ i).z = _
  unfold Second.L
  ring

theorem geo_inverse (u : Rep K) (hu : (φ u)^n = 0) :
    (1-φ u) * φ (geo n u) = 1 := by
  simp only [geo,map_sum,map_pow]
  rw [← neg_sub,neg_mul,mul_geom_sum,hu,zero_sub,neg_neg]

namespace Correct
variable {d n φ}

theorem chart (h : Correct d n φ) :
    Second (d.evalState φ) (φ (C d.x)) (φ (C d.t)) (φ (param 0)) (φ (param 1))
      (φ (param 2)) := by
  refine ⟨h.inverse,?_,?_,rfl,?_,?_,?_,?_⟩ <;>
    simp only [evalState,state,map_mul,map_sub,map_add,map_pow,map_ofNat]

theorem rest_nil (h : Correct d n φ) :
    (φ (d.restStep i))^n = 0 := by
  have hr : d.restStep i = param 5*(C d.t*d.W i-param 5*C d.t) := by
    change param 5*C d.t*d.W i - (param 5)^2*C d.t = _
    ring
  rw [hr,map_mul,mul_pow,h.nilpotent,zero_mul]

theorem act_nil (h : Correct d n φ) :
    (φ (d.actStep i))^n = 0 := by
  have hr : d.actStep i = param 5*((C d.t+1-param 5*C d.t)*C (d.u i)) := by
    change (param 5*C d.t+param 5-(param 5)^2*C d.t)*C (d.u i) = _
    ring
  rw [hr,map_mul,mul_pow,h.nilpotent,zero_mul]

theorem valid (h : Correct d n φ) :
    Valid (d.evalState φ) (d.evalSite n φ i) := by
  constructor
  · change (1+φ d.state.a-φ (if d.active i then C (d.v i)+d.state.a else d.state.T*d.W i))*
      φ (if d.active i then C (d.z i) else geo n (d.restStep i)) = 1
    by_cases hi : d.active i = true
    · rw [ite_eq_left hi,ite_eq_left hi,map_add,add_sub_add_right_eq_sub,h.phase i hi]
    · rw [ite_eq_right hi,ite_eq_right hi,show 1+φ d.state.a-φ (d.state.T*d.W i) =
        1-φ (d.restStep i) by rw [restStep,map_sub]; ring]
      exact geo_inverse n φ _ (h.rest_nil i)
  · change d.active i = true →
      (φ (if d.active i then C (d.v i)+d.state.a else d.state.T*d.W i)-φ d.state.a)*
      φ (C (d.u i)) = 1
    intro hi
    rw [ite_eq_left hi,map_add,add_sub_cancel_right,h.act i hi]
  · change d.active i = false →
      φ (if d.active i then C (d.v i)+d.state.a else d.state.T*d.W i) =
      φ d.state.T * φ (d.W i)
    intro hi
    simp [hi]

theorem denominator (h : Correct d n φ) :
    d.evalDen n φ i * φ (d.normal n i) = 1 := by
  change (if d.active i then (-φ d.state.T+
    φ (if d.active i then C (d.v i)+d.state.a else d.state.T*d.W i)-φ d.state.ρ)*
    φ (C (d.u i)) else 1+φ (C d.x)-φ (d.W i)) * _ = 1
  rw [normal]
  by_cases hi : d.active i = true
  · rw [ite_eq_left hi,ite_eq_left hi,ite_eq_left hi,map_add]
    have h₁ : (-φ d.state.T+(φ (C (d.v i))+φ d.state.a)-φ d.state.ρ)*φ (C (d.u i)) =
        1-φ (d.actStep i) := by
      rw [actStep,map_mul,map_sub,map_add]
      linear_combination h.act i hi
    rw [h₁,geo_inverse n φ _ (h.act_nil i)]
  · rw [ite_eq_right hi,ite_eq_right hi,W,map_sub,map_add,map_one,sub_sub_cancel,
      ← map_mul,axis_cancel,map_one]

theorem hTerm_eq (h : Correct d n φ) :
    φ (d.hTerm n i) = H (d.evalState φ) (d.evalSite n φ i)*φ (d.normal n i) := by
  rw [hTerm,map_mul]
  congr 1
  cases hi : d.active i
  · have ha : (d.evalSite n φ i).active = false := hi
    rw [ite_eq_right Bool.false_ne_true,h.chart.h_eq (h.valid i) ha,d.eval_L]
    simp only [map_mul,map_add,map_ofNat,d.eval_K n φ i h.tau_eq]
    rfl
  · rw [ite_eq_left rfl,d.eval_H]

theorem uTerm_eq (h : Correct d n φ) :
    φ (d.uTerm n i) = U (d.evalState φ) (d.evalSite n φ i)*φ (d.normal n i) := by
  rw [uTerm,map_mul]
  congr 1
  cases hi : d.active i
  · have ha : (d.evalSite n φ i).active = false := hi
    rw [ite_eq_right Bool.false_ne_true,h.chart.u_eq (h.valid i) ha,d.eval_L]
    simp only [map_mul,map_add,map_sub,h.tau_eq,d.eval_K n φ i h.tau_eq]
    rfl
  · rw [ite_eq_left rfl,d.eval_U]

theorem tri_mult (a b c h₀ h₁ h₂ u₀ u₁ u₂ c₀₁ c₁₂ c₂₀ : R) :
    tri (h₀*a) (h₁*b) (h₂*c) (u₀*a) (u₁*b) (u₂*c)
      (c₀₁*a*b) (c₁₂*b*c) (c₂₀*c*a) =
    tri h₀ h₁ h₂ u₀ u₁ u₂ c₀₁ c₁₂ c₂₀ * (a*b*c) := by
  unfold tri
  ring

theorem realized (h : Correct d n φ) :
    φ (d.determinant n) = value (d.evalState φ)
        (d.evalSite n φ 0) (d.evalSite n φ 1) (d.evalSite n φ 2) *
      (φ (d.normal n 0)*φ (d.normal n 1)*φ (d.normal n 2)) := by
  rw [determinant]
  have hm (a b c u v w x y z : Rep K) :
      φ (tri a b c u v w x y z) = tri (φ a) (φ b) (φ c) (φ u) (φ v) (φ w)
        (φ x) (φ y) (φ z) := by simp only [tri,map_mul,map_add,map_sub,map_ofNat]
  rw [hm]
  simp only [h.hTerm_eq,h.uTerm_eq,pairTerm,map_mul,d.eval_cross]
  exact tri_mult ..

theorem exact_value (h : Correct d n φ) :
    φ (d.determinant n) * (d.evalDen n φ 0*d.evalDen n φ 1*d.evalDen n φ 2) =
      value (d.evalState φ) (d.evalSite n φ 0) (d.evalSite n φ 1) (d.evalSite n φ 2) := by
  rw [h.realized,mul_assoc,mul_comm (φ (d.normal n 0)*φ (d.normal n 1)*φ (d.normal n 2)),
    mul_mul_mul_comm (d.evalDen n φ 0*d.evalDen n φ 1),
    mul_mul_mul_comm (d.evalDen n φ 0),h.denominator,h.denominator,h.denominator]
  simp only [mul_one]

end Correct
end Turns.Reversal.Straight.Mark.Data

