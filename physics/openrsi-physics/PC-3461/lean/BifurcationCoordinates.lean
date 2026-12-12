import BifurcationSheet

/- Explicit analytic inverse of the three shooting coordinates on an
open neighborhood of the entire regular Kerr family. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 250000
noncomputable section
namespace PC3461.Bifurcation
open AdSResponse AdSSection Match Negative
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod

def β (g r : ℝ) := 1-3*(g+r)/2
def tilt (g r : ℝ) := (r-g)/(2*β g r)
def discr (z : Triple) := (1-z.1)^2-4*(z.2.1-z.1)
def target (z : Triple) := Nodal.closing z.1 z.2.1
def coords (z : Triple) : Triple :=
  (β z.1 (target z),tilt z.1 (target z),gap (input z))
def data (z : Triple) := param z.1 z.2.1 z.2.2

variable {b t e : ℝ} {u : Root} {z : Triple}

theorem Region.discriminant (h : Region b t) (e : ℝ) :
    0<discr (param b t e) ∧ target (param b t e)=nearG b (-t) := by
  have l : discr (param b t e)=(b*(1-t))^2 := by
    simp only [discr,param,nearP,nearG,mid]
    ring
  have p := mul_pos h.pos h.back
  refine ⟨by rw [l]; exact pow_pos p _,?_⟩
  change (1-nearG b t-Real.sqrt (discr (param b t e)))/2=_
  rw [l,Real.sqrt_sq p.le]
  unfold nearG mid
  ring

theorem beta_mid (b t : ℝ) : β (nearG b t) (nearG b (-t))=b := by
  unfold β nearG mid
  ring

theorem Region.coords_param (h : Region b t) (e : ℝ) :
    coords (param b t e)=(b,t,e) := by
  rw [coords,param_gap,(h.discriminant e).2,tilt]
  simp only [param,beta_mid,Prod.mk.injEq,true_and,and_true]
  rw [div_eq_iff (mul_pos (by norm_num) h.pos).ne']
  unfold nearG
  ring

theorem sqrt_analytic {x : ℝ} (p : 0<x) : AnalyticAt ℝ Real.sqrt x := by
  have d : AnalyticAt ℝ (fun y => Real.exp (Real.log y*(1/2))) x :=
    ((analyticAt_log p).mul analyticAt_const).rexp'
  apply d.congr
  filter_upwards [lt_mem_nhds p] with y j
  rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos j]

theorem Region.analytic_coords (h : Region b t) (e : ℝ) :
    AnalyticAt ℝ coords (param b t e) := by
  obtain ⟨s,f⟩ := h.discriminant e
  have d : AnalyticAt ℝ discr (param b t e) := by unfold discr; fun_prop
  have g : AnalyticAt ℝ target (param b t e) := by
    have a : AnalyticAt ℝ (fun z => Real.sqrt (discr z)) (param b t e) :=
      (sqrt_analytic s).comp d
    change AnalyticAt ℝ (fun z => (1-z.1-Real.sqrt (discr z))/2) _
    fun_prop
  have p : 0<β (param b t e).1 (target (param b t e)) := by
    rw [f]
    exact h.pos.trans_eq (beta_mid b t).symm
  unfold coords tilt gap input Nodal.kerr β at *
  fun_prop (disch := exact (mul_pos (by norm_num) p).ne')

theorem data_coords (p : 0<discr z) (l : 0<β z.1 (target z)) : data (coords z)=z := by
  have g : nearG (β z.1 (target z)) (tilt z.1 (target z))=z.1 := by
    unfold nearG mid tilt
    field_simp [l.ne']
    unfold β
    ring
  have r : nearG (β z.1 (target z)) (-tilt z.1 (target z))=target z := by
    unfold nearG mid tilt
    field_simp [l.ne']
    unfold β
    ring
  have o : nearP (β z.1 (target z)) (tilt z.1 (target z))=z.2.1 := by
    rw [nearP,g,r]
    unfold mid β target Nodal.closing
    unfold discr at p
    linear_combination (-1/4)*Real.sq_sqrt p.le
  simp only [data,coords,param,spin,g,o,gap,input]
  exact Prod.ext rfl (Prod.ext rfl (add_sub_cancel _ _))

theorem Region.inverse (h : Region b t) (e : ℝ) :
    ∀ᶠ z in 𝓝 (param b t e), Region (coords z).1 (coords z).2.1 ∧ data (coords z)=z := by
  have v := (h.analytic_coords e).continuousAt.tendsto
  rw [h.coords_param] at v
  have g : Continuous (fun z : Triple => (z.1,z.2.1)) := by fun_prop
  have d : Continuous discr := by unfold discr; fun_prop
  filter_upwards [((g.tendsto (b,t,e)).comp v).eventually h.near,
    (d.tendsto (param b t e)).eventually (lt_mem_nhds (h.discriminant e).1)] with z i j
  exact ⟨i,data_coords j i.pos⟩

theorem kerr_coords (h : ¬Nodal.nonlinear u) :
    Region (coords u.val).1 (coords u.val).2.1 ∧
    u.val=param (coords u.val).1 (coords u.val).2.1 0 := by
  let g := u.val.1
  let r := target u.val
  obtain ⟨a,d,l,q,o⟩ := Nodal.kerr_values h
  have m : 0<β g r := by
    change 0<1-2*g-r at l
    change 0<1-g-2*r at q
    unfold β
    linarith
  have x : β g r * tilt g r=(r-g)/2 := by unfold tilt; field_simp [m.ne']
  have v : 0<discr u.val := by
    rw [show discr u.val=(1-u.val.1-2*Nodal.closing u.val.1 u.val.2.1)^2 by
      unfold discr; linear_combination -4*o]
    exact pow_pos q _
  have s : Region (β g r) (tilt g r) := by
    change 0<1-2*g-r at l
    change 0<1-g-2*r at q
    change 0<g at a
    change 0<r at d
    refine ⟨m,?_,?_⟩
    · rw [tilt,abs_div,abs_of_pos (mul_pos (by norm_num) m),div_lt_one (mul_pos (by norm_num) m)]
      unfold β
      rw [abs_lt]
      constructor <;> linarith
    rw [x,abs_lt]
    unfold mid β
    constructor <;> linarith
  refine ⟨s,?_⟩
  have w := data_coords v m
  have z : (coords u.val).2.2=0 := sub_eq_zero.mpr (not_not.mp h)
  rw [data,z] at w
  exact w.symm

#print axioms Region.analytic_coords
#print axioms Region.inverse
#print axioms kerr_coords
end PC3461.Bifurcation
end
