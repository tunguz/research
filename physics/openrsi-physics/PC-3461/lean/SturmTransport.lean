import SturmMobius

/- The Möbius change preserves normal form exactly. In particular
there is no Schwarzian correction to the potential. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 250000
noncomputable section
namespace PC3461.Bifurcation
open AdSResponse AdSSection Match Negative
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod

def moveV (d : ℝ) (V : ℝ → ℝ) (x : ℝ) := jac d x^2*V (mob d x)
def moveF (d : ℝ) (f : ℝ → ℝ) (x : ℝ) := lin d x*f (mob d x)
def moveJ (d : ℝ) (f j : ℝ → ℝ) (x : ℝ) :=
  d*f (mob d x)+(1-d^2)/lin d x*j (mob d x)

variable {t d x : ℝ} {V f j : ℝ → ℝ}

theorem Equation.transport (r : Equation V f j) (h : Choice t d) :
    Equation (moveV d V) (moveF d f) (moveJ d f j) := by
  have m : ContinuousOn (mob d) Global.I := fun _ i => (h.mob_d i).continuousAt.continuousWithinAt
  have p : ContinuousOn (lin d) Global.I := by unfold lin; fun_prop
  have a := r.c.comp m h.maps
  have b := r.d.comp m h.maps
  refine ⟨p.mul a,(continuousOn_const.mul a).add
    ((continuousOn_const.div p (fun _ i => (h.den i).ne')).mul b),?_,?_⟩
  · intro x i
    have q := (h.den (Ioo_subset_Icc_self i)).ne'
    refine ((lin_d d x).fun_mul ((r.first _ (h.image i)).comp x
      (h.mob_d (Ioo_subset_Icc_self i)))).congr_deriv ?_
    simp only [Function.comp_apply,moveJ,jac]
    field_simp [q]
  intro x i
  have q := (h.den (Ioo_subset_Icc_self i)).ne'
  have l := h.mob_d (Ioo_subset_Icc_self i)
  have e := (r.first _ (h.image i)).comp x l
  have g := (r.second _ (h.image i)).comp x l
  have s := (hasDerivAt_const x (1-d^2)).fun_div (lin_d d x) q
  refine ((e.const_mul d).fun_add (s.fun_mul g)).congr_deriv ?_
  simp only [Function.comp_apply,moveV,moveF,jac]
  field_simp [q]
  ring

theorem Choice.nodes (h : Choice t d) (f : ℝ → ℝ) :
    BijOn (mob d) (Bifurcation.nodes (moveF d f)) (Bifurcation.nodes f) := by
  have l (x : ℝ) (i : x ∈ Global.J) : moveF d f x=0 ↔ f (mob d x)=0 :=
    (mul_eq_zero.trans (or_iff_right (h.den (Ioo_subset_Icc_self i)).ne'))
  refine ⟨fun _ i => ⟨h.image i.1,(l _ i.1).mp i.2⟩,
    h.bij.injOn.mono fun _ i => i.1,?_⟩
  intro y i
  obtain ⟨x,a,rfl⟩ := h.bij.surjOn i.1
  exact ⟨x,⟨a,(l _ a).mpr i.2⟩,rfl⟩

theorem Dirichlet.transport (r : Dirichlet V f j) (h : Choice t d) :
    Dirichlet (moveV d V) (moveF d f) (moveJ d f j) :=
  ⟨r.toEquation.transport h,by simp [moveF,moveJ,h.left,r.left],
    by simp [moveF,moveJ,h.right,r.right],(h.nodes f).finite_iff_finite.mpr r.fin⟩

#print axioms Dirichlet.transport
end PC3461.Bifurcation
end
