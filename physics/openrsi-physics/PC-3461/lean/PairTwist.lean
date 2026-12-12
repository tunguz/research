import PairVolume

/- Direct naturality of h ∧ dh. No differential-form axioms and no
prior identification of either Killing direction are used. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace PC3461.Pair
open Global

def ray (x u : T) (t : ℝ) := x+t • u
@[simp] theorem ray_zero (x u : T) : ray x u 0 = x := by simp [ray]
theorem ray_d (x u : T) : HasDerivAt (ray x u) u 0 := by
  simpa only [one_smul] using! (((hasDerivAt_id' (0:ℝ)).smul_const u).const_add x)

variable {a b : Space} {x : T} {f : T → T}
abbrev D₂ (f : T → T) := fderiv ℝ (D f)
theorem along {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : T → F} (hg : DifferentiableAt ℝ G x) (u : T) :
    HasDerivAt (fun t => G (ray x u t)) (fderiv ℝ G x u) 0 :=
  hg.hasFDerivAt.comp_hasDerivAt_of_eq 0 (ray_d x u) (ray_zero x u).symm

theorem proj {F : ℝ → T} {y : T} (p : T →L[ℝ] ℝ) (hd : HasDerivAt F y 0) :
    HasDerivAt (fun t => p (F t)) (p y) 0 := p.hasFDerivAt.comp_hasDerivAt 0 hd

theorem d2 (h : ContDiffAt ℝ 2 f x) : DifferentiableAt ℝ (D f) x :=
  ((h.fderiv_right (m:=1) (by norm_num)).differentiableAt (by simp))

def radial (a : Space) (t : ℝ) := -deriv a.G t/a.G t
def ratio (a : Space) (t : ℝ) := a.P t/a.G t
def coeff (a : Space) (x : T) (u : T) :=
  deriv (radial a) x.1*u.1 + deriv (ratio a) x.1*(shear (a.ω x.1) u).2.1 +
    ratio a x.1*deriv a.ω x.1*u.2.2

theorem expand (a : Space) (x u : T) :
    one a x u = radial a x.1*u.1+ratio a x.1*(u.2.1+a.ω x.1*u.2.2) := by
  simp only [one,radial,ratio,shear,div_eq_mul_inv]
  ring

theorem dOne (ha : Twisted a) {F U : ℝ → T} {u z : T}
    (hx : F 0 ∈ dom) (df : HasDerivAt F u 0) (du : HasDerivAt U z 0) :
    HasDerivAt (fun t => one a (F t) (U t))
      (u.1*coeff a (F 0) (U 0) + one a (F 0) z) 0 := by
  have hi : X (F 0) ∈ J := hx
  have n := Icc_mem_nhds hi.1 hi.2
  have hg := a.model.pg _ (Ioo_subset_Icc_self hi)
  have cg := a.model.cg.contDiffAt n
  have cr : DifferentiableAt ℝ (radial a) (X (F 0)) :=
    ((cg.derivWithin (m:=∞) (by simp)).differentiableAt (by simp)).neg.div
      (cg.differentiableAt (by simp)) hg.ne'
  have cq : DifferentiableAt ℝ (ratio a) (X (F 0)) :=
    ((a.model.cp.contDiffAt n).differentiableAt (by simp)).div
      (cg.differentiableAt (by simp)) hg.ne'
  have cw := (ha.smooth.contDiffAt n).differentiableAt (by simp)
  have dg := (cr.hasDerivAt.comp 0 (proj X df)).fun_mul (proj X du)
  have dh := (cq.hasDerivAt.comp 0 (proj X df)).fun_mul
    ((proj Y du).fun_add ((cw.hasDerivAt.comp 0 (proj X df)).fun_mul (proj Z du)))
  simp_rw [expand]
  refine (dg.fun_add dh).congr_deriv ?_
  simp only [Function.comp_apply,coeff,shear]
  change deriv (radial a) (F 0).1*u.1*(U 0).1+radial a (F 0).1*z.1+
    (deriv (ratio a) (F 0).1*u.1*((U 0).2.1+a.ω (F 0).1*(U 0).2.2)+
      ratio a (F 0).1*(z.2.1+(deriv a.ω (F 0).1*u.1*(U 0).2.2+a.ω (F 0).1*z.2.2))) = _
  ring

def curl (a : Space) (x u v : T) := u.1*coeff a x v-v.1*coeff a x u
def twist (a : Space) (x u v w : T) :=
  one a x u*curl a x v w+one a x v*curl a x w u+one a x w*curl a x u v

theorem density (ha : Twisted a) (hx : x ∈ dom) (u v w : T) :
    twist a x u v w = -(Real.sqrt a.K/a.G x.1^3)*vol u v w := by
  have hg := a.model.pg _ (Ioo_subset_Icc_self (show x.1 ∈ J from hx))
  have hp := a.model.pp _ (Ioo_subset_Icc_self (show x.1 ∈ J from hx))
  have eq : twist a x u v w = -(ratio a x.1)^2*deriv a.ω x.1*vol u v w := by
    simp only [twist,curl,expand,coeff,vol,shear]
    ring
  rw [eq,(ha.law _ hx).deriv,ratio]
  field_simp

def PairEq (a b : Space) (f : T → T) (x : T) : Prop :=
  MetricEq a b f x ∧ ∀ u, one a x u = one b (f x) (D f x u)

structure Local (a b : Space) (f : T → T) (x : T) : Prop where
  left : x ∈ dom
  right : f x ∈ dom
  smooth : ContDiffAt ℝ 3 f x
  data : ∀ᶠ y in 𝓝 x, PairEq a b f y

theorem Local.df (h : Local a b f x) : DifferentiableAt ℝ f x :=
  h.smooth.differentiableAt (by norm_num)
theorem Local.met (h : Local a b f x) : MetricEq a b f x := h.data.self_of_nhds.1
theorem Local.near (h : Local a b f x) : ∀ᶠ y in 𝓝 x, Local a b f y := by
  filter_upwards [opened.eventually_mem h.left,h.df.continuousAt.eventually (opened.eventually_mem h.right),
    h.smooth.eventually (by norm_num),h.data.eventually_nhds] with y a b c d
  exact ⟨a,b,c,d⟩

theorem Local.curl (ha : Twisted a) (hb : Twisted b) (h : Local a b f x) (u v : T) :
    Pair.curl a x u v = Pair.curl b (f x) (D f x u) (D f x v) := by
  have c := h.smooth.of_le (show (2:WithTop ℕ∞) ≤ 3 by norm_num)
  have step (p q : T) :
      p.1*coeff a x q = (D f x p).1*coeff b (f x) (D f x q)+one b (f x) (D₂ f x p q) := by
    have e : ∀ᶠ t in 𝓝 (0:ℝ), PairEq a b f (ray x p t) :=
      (ray_d x p).continuousAt.eventually (by rw [ray_zero]; exact h.data)
    have de := (along (d2 c) p).clm_apply (hasDerivAt_const (0:ℝ) q)
    have df := along h.df p
    have y := dOne hb (by simpa only [ray_zero] using h.right) df de
    have z := dOne ha (by simpa only [ray_zero] using h.left) (ray_d x p) (hasDerivAt_const _ q)
    have m := z.unique (y.congr_of_eventuallyEq (e.mono (fun _ hy => hy.2 q)))
    simpa only [ray_zero,map_zero,add_zero,show one a x 0=0 by simp [one,shear]] using m
  have sym : D₂ f x v u = D₂ f x u v := c.isSymmSndFDerivAt (by simp) v u
  unfold Pair.curl
  rw [step u v,step v u,sym]
  ring

theorem Local.twist (ha : Twisted a) (hb : Twisted b) (h : Local a b f x) (u v w : T) :
    Pair.twist a x u v w = Pair.twist b (f x) (D f x u) (D f x v) (D f x w) := by
  have e := h.data.self_of_nhds.2
  rw [Pair.twist,Pair.twist,e u,e v,e w,h.curl ha hb,h.curl ha hb,h.curl ha hb]

#print axioms density
#print axioms Local.curl
#print axioms Local.twist
end PC3461.Pair
end
