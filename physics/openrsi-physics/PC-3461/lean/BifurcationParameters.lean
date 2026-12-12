import BifurcationChart

/- Coordinates on the Kerr family, with e the first-axis defect
transverse to the family. The parameter t is the affine slope divided
by the positive coefficient b of the quadratic factor in Q. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 250000
noncomputable section
namespace PC3461.Bifurcation
open AdSResponse AdSSection Match Negative
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod

def mid (b : ℝ) := (1-b)/3
def warp (b t : ℝ) := Kerr.G (mid b) (b*t)
def shape (t x : ℝ) := (1-x^2)*(1-t*x)
def speed (t x : ℝ) := -t-2*x+3*t*x^2
def weight (b t x : ℝ) := (6-28*warp b t x)/b
def normP (b t : ℝ) := Kerr.P (-1) 1 (mid b) (b*t)
def normQ (b t : ℝ) := Kerr.Q (-1) 1 (mid b) (b*t)
def nearG (b t : ℝ) := mid b-b*t
def nearP (b t : ℝ) := nearG b t + (1-2*mid b)*nearG b (-t)
def spin (b t : ℝ) := Nodal.kerr (nearG b t) (nearP b t)
def launch (b t κ : ℝ) : Data := (nearG b t,nearP b t,κ,spin b t)
def param (b t e : ℝ) : Triple := (nearG b t,nearP b t,spin b t+e)
def scale (b t κ : ℝ) := κ/(2*b*(1+t))
def otherSlope (t : ℝ) := (1-t)/(1+t)
def coordinate (b t κ x : ℝ) := scale b t κ * (1+x)

structure Region (b t : ℝ) : Prop where
  pos : 0<b
  small : |t|<1
  width : |b*t| < mid b

variable {b t x κ : ℝ}

theorem Region.symmetric (h : Region b t) : Region b (-t) :=
  ⟨h.pos,by simpa using h.small,by simpa using h.width⟩

theorem Region.forward (h : Region b t) : 0<1+t := by linarith [(abs_lt.mp h.small).1]
theorem Region.back (h : Region b t) : 0<1-t := sub_pos.mpr (abs_lt.mp h.small).2
theorem Region.slope (h : Region b t) : 0<otherSlope t := div_pos h.back h.forward

theorem Region.scale_pos (h : Region b t) (p : 0<κ) : 0<scale b t κ :=
  div_pos p (mul_pos (mul_pos (by norm_num) h.pos) h.forward)

theorem Region.same (h : Region b t) : scale b (-t) (otherSlope t)=scale b t 1 := by
  unfold otherSlope scale
  rw [← sub_eq_add_neg]
  field_simp [h.back.ne',h.forward.ne',h.pos.ne']

theorem Region.near (h : Region b t) : ∀ᶠ z in 𝓝 (b,t), Region z.1 z.2 := by
  have a : Continuous (fun z : ℝ × ℝ => |z.2|) := by fun_prop
  have d : Continuous (fun z : ℝ × ℝ => mid z.1-|z.1*z.2|) := by unfold mid; fun_prop
  filter_upwards [(continuous_fst.tendsto (b,t)).eventually (lt_mem_nhds h.pos),
    (a.tendsto (b,t)).eventually (gt_mem_nhds h.small),
    (d.tendsto (b,t)).eventually (lt_mem_nhds (sub_pos.mpr h.width))] with z p s w
  exact ⟨p,s,sub_pos.mp w⟩

theorem Region.kerr (h : Region b t) : Kerr.Range (-1) 1 (mid b) (b*t) := by
  refine ⟨by norm_num,h.width,?_,?_⟩
  · unfold mid
    linarith [mul_pos h.pos h.forward]
  unfold mid
  linarith [mul_pos h.pos h.back]

theorem warp_neg (b t x : ℝ) : warp b (-t) (-x)=warp b t x := by
  unfold warp Kerr.G
  ring

theorem shape_neg (t x : ℝ) : shape (-t) (-x)=shape t x := by unfold shape; ring

theorem weight_neg (b t x : ℝ) : weight b (-t) (-x)=weight b t x := by
  rw [weight,weight,warp_neg]

theorem dshape (t x : ℝ) : HasDerivAt (shape t) (speed t x) x := by
  have d := hasDerivAt_id' x
  exact (((d.fun_pow 2).const_sub 1).fun_mul ((d.const_mul t).const_sub 1)).congr_deriv
    (by unfold speed; ring)

theorem area (b t x : ℝ) : normQ b t x=b*shape t x := by
  unfold normQ Kerr.Q mid shape
  ring

theorem rate (b t x : ℝ) : HasDerivAt (normQ b t) (b*speed t x) x :=
  ((dshape t x).const_mul b).congr_of_eventuallyEq (Eventually.of_forall (area b t))

theorem Region.shape_pos (h : Region b t) (i : x ∈ Global.J) : 0<shape t x := by
  have p : 0<normQ b t x := h.kerr.pq i
  rw [area,mul_pos_iff_of_pos_left h.pos] at p
  exact p

theorem spin_eq (b t : ℝ) : spin b t=Kerr.K (-1) 1 (mid b) (b*t) := by
  unfold spin Nodal.kerr nearP nearG Kerr.K
  ring

theorem spin_neg (b t : ℝ) : spin b (-t)=spin b t := by
  rw [spin_eq,spin_eq]
  unfold Kerr.K
  ring

theorem G_left (b t : ℝ) : warp b t (-1)=nearG b t := by unfold warp Kerr.G nearG; ring
theorem G_right (b t : ℝ) : warp b t 1=nearG b (-t) := by unfold warp Kerr.G nearG; ring

theorem P_left (h : Region b t) : normP b t (-1)=nearP b t := by
  have g : 0<Kerr.G (mid b) (b*t) (-1) := h.kerr.pg (by norm_num)
  unfold normP Kerr.P
  rw [div_eq_iff g.ne']
  unfold Kerr.N Kerr.G nearP nearG
  ring

theorem P_right (h : Region b t) : normP b t 1=nearP b (-t) := by
  have g : 0<Kerr.G (mid b) (b*t) 1 := h.kerr.pg (by norm_num)
  unfold normP Kerr.P
  rw [div_eq_iff g.ne']
  unfold Kerr.N Kerr.G nearP nearG
  ring

theorem Region.pos_data (h : Region b t) (p : 0<κ) : positive (launch b t κ) :=
  ⟨(h.kerr.pg (x:= -1) (by norm_num)).trans_eq (G_left b t),
    (h.kerr.pp (x:= -1) (by norm_num)).trans_eq (P_left h),p⟩

theorem param_gap (b t e : ℝ) : gap (input (param b t e))=e := by
  change spin b t+e-spin b t=e
  ring

theorem Kerr_input (b t : ℝ) : input (param b t 0)=launch b t 1 := by
  simp only [input,param,add_zero,launch]

#print axioms Region.kerr
#print axioms spin_eq
#print axioms param_gap
end PC3461.Bifurcation
end
