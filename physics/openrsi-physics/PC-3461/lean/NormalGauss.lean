import NormalVariation

/- Gauss lemma in exponential coordinates. First prove constant
speed along each geodesic. Differentiating this identity with respect
to the initial tangent and applying the first variation formula
gives the mixed radial identity. -/
open Set Filter Topology Metric
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 500000
noncomputable section
namespace PC3461.Geodesic.Spray.Family
open PC3461.Action
attribute [local instance] iD iD' iM iM' iT iT'

variable {U : Set T} {g : T → MetricForm} {d : LocalMetric g U}
  {b : T → Stage} {r : ℝ} (h : d.spray.Family b r) {y : T}
include h

theorem along {t : ℝ} (hy : y ∈ ball 0 r) (ht : t ∈ Icc (0:ℝ) 1)
    {u v : ℝ → T} {u' v' : T} (du : HasDerivAt u u' t) (dv : HasDerivAt v v' t) :
    HasDerivAt (fun s : ℝ => coef g (exp b) (s • y) (u s) (v s))
      (grad g (exp b) (t • y) y (u t) (v t)+
        coef g (exp b) (t • y) u' (v t)+coef g (exp b) (t • y) (u t) v') t := by
  have e : t • y ∈ ball 0 r := scaled_mem hy ⟨t,ht⟩
  exact coef_D (d.smooth _ (h.image e)) (h.smooth_exp e) (scale_D y t) du dv

theorem diagonal (hy : y ∈ ball 0 r) : coef g (exp b) y y y=g 0 y y := by
  let F (t : ℝ) := coef g (exp b) (t • y) y y
  have c : ContinuousOn F (Icc (0:ℝ) 1) := fun t ht =>
    (h.along hy ht (hasDerivAt_const t y) (hasDerivAt_const t y)).continuousAt.continuousWithinAt
  have j (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : HasDerivAt F 0 t := by
    apply (h.along hy (Ioo_subset_Icc_self ht) (hasDerivAt_const t y)
      (hasDerivAt_const t y)).congr_deriv
    rw [h.speed_D_zero ht.1.ne' (scaled_mem hy ⟨t,Ioo_subset_Icc_self ht⟩)]
    simp [coef]
  obtain ⟨_,_,e⟩ := exists_hasDerivAt_eq_slope F (fun _ => 0) zero_lt_one c j
  have m : F 1=F 0 := by simpa using (sub_eq_zero.mp (by simpa using e.symm : F 1-F 0=0))
  simpa [F,coef,Jac,h.centered_exp,h.derivative_exp.fderiv] using m

theorem variation_speed (hy : y ∈ ball 0 r) (w : T) :
    grad g (exp b) y w y y + 2*coef g (exp b) y y w = 2*g 0 y w := by
  let z (t : ℝ) := y+t • w
  have dz : HasDerivAt z w 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const w).const_add y
  have u : z 0=y := by simp [z]
  have e : z 0 ∈ ball 0 r := by rwa [u]
  have i := coef_D (d.smooth _ (h.image e)) (h.smooth_exp e) dz dz dz
  have j := ((hasDerivAt_const (0:ℝ) (g 0)).clm_apply dz).clm_apply dz
  have m := i.unique (j.congr_of_eventuallyEq (by
    filter_upwards [dz.continuousAt.eventually (isOpen_ball.eventually_mem e)] with t ht
    exact h.diagonal ht))
  simp only [u,zero_apply,zero_add] at m
  rw [h.coef_sym hy w y,d.sym _ d.zero w y] at m
  linarith

theorem mixed_speed (hy : y ∈ ball 0 r) (w : T) :
    grad g (exp b) y y y w + coef g (exp b) y y w = g 0 y w := by
  linarith [h.variation_speed hy w,h.variation hy w]

theorem gauss (hy : y ∈ ball 0 r) (w : T) : coef g (exp b) y y w=g 0 y w := by
  let F (t : ℝ) := coef g (exp b) (t • y) (t • y) w
  have c : ContinuousOn F (Icc (0:ℝ) 1) := fun t ht =>
    (h.along hy ht (scale_D y t) (hasDerivAt_const t w)).continuousAt.continuousWithinAt
  have j (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : HasDerivAt F (g 0 y w) t := by
    apply (h.along hy (Ioo_subset_Icc_self ht) (scale_D y t)
      (hasDerivAt_const t w)).congr_deriv
    have m : t • y ∈ ball 0 r := scaled_mem hy ⟨t,Ioo_subset_Icc_self ht⟩
    have u := h.mixed_speed m w
    rw [grad_scale,coef_scale,map_smul,smul_apply,smul_eq_mul] at u
    rw [show coef g (exp b) (t • y) (t • y) 0=0 by simp [coef],add_zero]
    apply mul_left_cancel₀ ht.1.ne'
    rw [mul_add,u]
  obtain ⟨_,_,e⟩ := exists_hasDerivAt_eq_slope F (fun _ => g 0 y w) zero_lt_one c j
  simpa [F,coef] using e.symm

#print axioms diagonal
#print axioms variation_speed
#print axioms gauss
end PC3461.Geodesic.Spray.Family
end
