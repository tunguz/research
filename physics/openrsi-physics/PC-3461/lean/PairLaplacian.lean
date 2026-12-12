import PairScale

/- The divergence of the recovered gradient fixes its remaining
scale. We differentiate the oriented volume of three columns, so no
choice of connection or global coordinates enters this argument. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace PC3461.Pair
open Global

variable {a b : Space} {f : T → T} {x : T} {c : ℝ}

theorem dvol {F H J : ℝ → T} {u v w : T} (d : HasDerivAt F u 0)
    (e : HasDerivAt H v 0) (l : HasDerivAt J w 0) :
    HasDerivAt (fun y => vol (F y) (H y) (J y))
      (vol u (H 0) (J 0) + vol (F 0) v (J 0) + vol (F 0) (H 0) w) 0 := by
  have term {U V W : ℝ → T} {p q r : T} (h : HasDerivAt U p 0)
      (k : HasDerivAt V q 0) (g : HasDerivAt W r 0) :=
    (proj X h).fun_mul (((proj Y k).fun_mul (proj Z g)).fun_sub
      ((proj Z k).fun_mul (proj Y g)))
  refine (((term d e l).fun_add (term e l d)).fun_add (term l d e)).congr_deriv ?_
  simp only [vol,show ⇑X = Prod.fst from rfl,show ⇑Y = fun z => z.2.1 from rfl,
    show ⇑Z = fun z => z.2.2 from rfl]
  ring

theorem dgrad (a : Space) {U : ℝ → T} {u : T} (h : U 0 ∈ dom) (d : HasDerivAt U u 0) :
    HasDerivAt (fun t => grad a (U t)) ((lap a (U 0)*u.1) • i) 0 := by
  have e : HasDerivAt (flux a.Q a.G) (lap a (U 0)) (X (U 0)) :=
    (a.model.u _ h).congr_deriv (by unfold lap; ring)
  refine ((e.comp 0 (proj X d)).prodMk ((hasDerivAt_const _ (0:ℝ)).prodMk
    (hasDerivAt_const _ (0:ℝ)))).congr_deriv ?_
  simp [i,show X u = u.1 from rfl]

theorem Scaling.mixed (h : Local a b f x) (s : Scaling a b f x c) (u : T) :
    D₂ f x (c • grad a x) u =
      (lap b (f x)*(D f x u).1) • i - (c*lap a x*u.1) • D f x i := by
  have sm := h.smooth.of_le (show (2:WithTop ℕ∞) ≤ 3 by norm_num)
  have ne : ∀ᶠ y in 𝓝 x, grad b (f y) = D f y (c • grad a y) := by
    filter_upwards [h.near,s.eventually_nhds] with y hy sy
    rw [map_smul]
    exact Scaling.grad_eq hy sy
  have hg := dgrad b (by simpa using h.right) (along h.df u)
  have hf := dgrad a (by simpa using h.left) (ray_d x u)
  have dp := (along (d2 sm) u).clm_apply (hf.const_smul c)
  have ev : ∀ᶠ t in 𝓝 (0:ℝ), grad b (f (ray x u t)) =
      D f (ray x u t) (c • grad a (ray x u t)) :=
    (ray_d x u).continuousAt.eventually (by rw [ray_zero]; exact ne)
  have eq := dp.unique (hg.congr_of_eventuallyEq (ev.mono (fun _ ht => ht.symm)))
  simp only [Pi.smul_apply,ray_zero,map_smul,smul_smul,← mul_assoc] at eq
  rw [show D₂ f x (c • grad a x) u = D₂ f x u (c • grad a x)
    from sm.isSymmSndFDerivAt (by simp) _ _]
  rw [map_smul]
  exact eq_sub_of_add_eq eq

private theorem trace (p q r : T) (A B : ℝ) :
    vol ((B*p.1) • i - (A*i.1) • p) q r +
    vol p ((B*q.1) • i - (A*j.1) • p) r +
    vol p q ((B*r.1) • i - (A*k.1) • p) = (B-A)*vol p q r := by
  simp [vol,i,j,k]
  ring

theorem Scaling.lap (ha : Twisted a) (hb : Twisted b) (h : Local a b f x)
    (s : Scaling a b f x c) : Pair.lap b (f x) = c*Pair.lap a x := by
  let p := c • grad a x
  have e : ∀ᶠ t in 𝓝 (0:ℝ), Local a b f (ray x p t) :=
    (ray_d x p).continuousAt.eventually (by rw [ray_zero]; exact h.near)
  have df := along (d2 (h.smooth.of_le (show (2:WithTop ℕ∞) ≤ 3 by norm_num))) p
  have col (u : T) : HasDerivAt (fun t => D f (ray x p t) u) (D₂ f x p u) 0 := by
    simpa only [map_zero,add_zero] using! df.clm_apply (hasDerivAt_const (0:ℝ) u)
  have ev : (fun t => jac f (ray x p t)) =ᶠ[𝓝 (0:ℝ)] fun _ => 1 :=
    e.mono (fun _ hy => (hy.oriented ha hb).1)
  have de := (dvol (col i) (col j) (col k)).unique
    ((hasDerivAt_const (0:ℝ) (1:ℝ)).congr_of_eventuallyEq ev)
  simp only [ray_zero,p,s.mixed h,trace] at de
  have hj : vol (D f x i) (D f x j) (D f x k) = 1 := (h.oriented ha hb).1
  rw [hj,mul_one] at de
  exact sub_eq_zero.mp de

theorem Local.unit (ha : Twisted a) (hb : Twisted b) (h : Local a b f x) :
    Scaling a b f x 1 ∧ a.K = b.K := by
  obtain ⟨c,hc,s⟩ := h.scale ha hb
  have eq := s.lap ha hb h
  have pg := positive a h.left
  unfold Pair.lap at eq
  rw [s.norm h,s.self_of_nhds,show c^2*a.P x.1/(c*a.G x.1)=c*(a.P x.1/a.G x.1)
    from by field_simp] at eq
  have ec : c = 1 := by linarith
  subst c
  have sq := (h.oriented ha hb).2
  rw [s.self_of_nhds,one_mul,div_left_inj' (pow_pos pg _).ne'] at sq
  exact ⟨s,(Real.sqrt_inj ha.pos.le hb.pos.le).mp sq⟩

#print axioms dgrad
#print axioms Scaling.mixed
#print axioms Scaling.lap
#print axioms Local.unit
end PC3461.Pair
end
