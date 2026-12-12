import SturmTail

/- A parabolic upper barrier for Q from the exact divergence identity.
Only two elementary monotonicity arguments and two mean-value points
are needed. No bounds on the length or endpoint speeds are assumed. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 500000
noncomputable section
namespace PC3461.Nodal
open AdSResponse AdSSection Match Negative
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod

open Bifurcation.AxisBounds

namespace Barrier

def threshold (s : ℝ) := (32:ℝ)/729/(1+s^2)^3

variable {s g l j K x a b : ℝ} {u : Root}

theorem lower (hg : 0<g) (hl : 0<l) (hj : 0<j)
    (hk : threshold s≤g^3*l^2*j) : 2/3≤(1+s^2)*g*(l+j) := by
  have e : 27*(g^3*l^2*j) ≤ 4*(g*(l+j))^3 := by
    linarith only [show 0 ≤ g^3*(l-2*j)^2*(4*l+j) by positivity]
  have k := (div_le_iff₀ (show 0<(1+s^2)^3 by positivity)).mp hk
  have y := mul_le_mul_of_nonneg_right e (show 0≤(1+s^2)^3 by positivity)
  by_contra! z
  have p := pow_lt_pow_left₀ z (by positivity) (by decide : (3:ℕ) ≠ 0)
  linarith only [p,y,k]

theorem slopes (p : 0<s) (hg : 0<g) (hl : 0<l) (hj : 0<j)
    (hk : threshold s≤g^3*l^2*j) :
    0<(1+s^2)*(6*g+l+j-4)+4*s^2 ∧
    0≤(1+s^2)*(6*g+l+j-4)+4*s^2+2*s*(-2+6*g) := by
  have y := lower hg hl hj hk
  constructor
  · apply pos_of_mul_pos_right _ hg.le
    have v := sq_pos_of_pos p
    linarith only [y,sq_nonneg (3*g-1),mul_pos v (sq_pos_of_pos hg)]
  apply nonneg_of_mul_nonneg_right _ hg
  linarith only [y,sq_nonneg (3*g-1+3*g*s)]

def primitive (u : Root) (s x : ℝ) :=
  (1+s^2)*(2*(area u x*(deriv (warp u) x/warp u x))+
    area u x*(deriv (prof u).p x/(prof u).p x))+4*s^2*x

theorem primitive_mono (p : 0<s) (k : threshold s≤u.val.2.2) :
    StrictMonoOn (primitive u s) (segment u) ∧
      MonotoneOn (fun z => primitive u s z+2*s*speedQ u z) (segment u) := by
  let h := (prof u).sys
  have c : ContinuousOn (primitive u s) (segment u) :=
    (continuousOn_const.mul ((continuousOn_const.mul (NegativeBound.contFlux h h.cg h.pg)).add
      (NegativeBound.contFlux h h.cp h.pp))).add (continuousOn_const.mul continuousOn_id)
  let T := fun z => (1+s^2)*(6*(prof u).g z+(prof u).p z/(prof u).g z+
    u.val.2.2/((prof u).g z*(prof u).p z^2)-4)+4*s^2
  have d (z : ℝ) (i : z ∈ Ioo 0 (extent u)) : HasDerivAt (primitive u s) (T z) z := by
    refine (((((h.u z i).const_mul 2).fun_add (h.v z i)).const_mul (1+s^2)).fun_add
      ((hasDerivAt_id' z).const_mul (4*s^2))).congr_deriv ?_
    unfold T
    ring
  have y (z : ℝ) (i : z ∈ Ioo 0 (extent u)) : 0<T z ∧ 0≤T z+2*s*(-2+6*warp u z) := by
    have g := h.pg z (Ioo_subset_Icc_self i)
    have v := h.pp z (Ioo_subset_Icc_self i)
    have j := twist u
    refine slopes p g (by positivity) (by positivity) (k.trans_eq ?_)
    field_simp
  constructor
  · apply strictMonoOn_of_deriv_pos (convex_Icc _ _) c
    rw [interior_Icc]
    exact fun z i => (y z i).1.trans_eq (d z i).deriv.symm
  apply monotoneOn_of_hasDerivWithinAt_nonneg (f':=fun z => T z+2*s*(-2+6*warp u z))
    (convex_Icc _ _) (c.add (continuousOn_const.mul (speed_cont u)))
  · rw [interior_Icc]
    exact fun z i => ((d z i).fun_add ((speed_d u i).const_mul _)).hasDerivWithinAt
  rw [interior_Icc]
  exact fun z i => (y z i).2

theorem velocity (p : 0<s) (k : threshold s≤u.val.2.2)
    (l : 0<a) (h : a<b) (r : b<extent u) :
    speedQ u a-speedQ u b<2*s*extent u := by
  have i : a ∈ segment u := ⟨l.le,(h.trans r).le⟩
  have j : b ∈ segment u := ⟨(l.trans h).le,r.le⟩
  obtain ⟨m,w⟩ := primitive_mono p k
  have v := m (left_mem_Icc.mpr (pos u).le) i l
  have z := m j (right_mem_Icc.mpr (pos u).le) r
  have e : primitive u s 0=0 := by simp [primitive,show area u 0=0 from (prof u).sys.qa]
  have d : primitive u s (extent u)=4*s^2*extent u := by
    simp [primitive,show area u (extent u)=0 from (prof u).sys.qb]
  apply lt_of_mul_lt_mul_left _ p.le
  linarith only [e,d,v,z,w i j h.le]

theorem parabolic (p : 0<s) (k : threshold s≤u.val.2.2) (i : x ∈ Ioo 0 (extent u)) :
    area u x<2*s*(x*(extent u-x)) := by
  obtain ⟨y,v,f⟩ := exists_hasDerivAt_eq_slope _ (speedQ u) i.1
    ((smooth_q u).continuousOn.mono (Icc_subset_Icc le_rfl i.2.le))
    (fun _ h => area_d u ⟨h.1,h.2.trans i.2⟩)
  obtain ⟨z,w,g⟩ := exists_hasDerivAt_eq_slope _ (speedQ u) i.2
    ((smooth_q u).continuousOn.mono (Icc_subset_Icc i.1.le le_rfl))
    (fun _ h => area_d u ⟨i.1.trans h.1,h.2⟩)
  rw [show area u 0=0 from (prof u).sys.qa,sub_zero,sub_zero,eq_div_iff i.1.ne'] at f
  rw [show area u (extent u)=0 from (prof u).sys.qb,eq_div_iff (sub_pos.mpr i.2).ne'] at g
  have h := velocity p k v.1 (v.2.trans w.1) w.2
  apply lt_of_mul_lt_mul_left _ (pos u).le
  have t := mul_pos i.1 (sub_pos.mpr i.2)
  linear_combination (x*(extent u-x))*h - (extent u-x)*f + x*g

#print axioms primitive_mono
#print axioms parabolic
end Barrier
end PC3461.Nodal
end
