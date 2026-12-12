import SturmCompare

/- A real Möbius self-map of the interval. Its center parameter d
satisfies t=2d/(1+d²), so its squared parameter is strictly increasing
in the absolute tilt. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 250000
noncomputable section
namespace PC3461.Bifurcation
open AdSResponse AdSSection Match Negative
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod

def incline (d : ℝ) := 2*d/(1+d^2)
def lin (d x : ℝ) := 1+d*x
def mob (d x : ℝ) := (x+d)/lin d x
def jac (d x : ℝ) := (1-d^2)/lin d x^2

structure Choice (t d : ℝ) : Prop where
  small : |d|<1
  eq : t=incline d

variable {b t d e u x : ℝ}

theorem choice (p : |t|<1) : ∃ d, Choice t d := by
  have c : Continuous incline := by unfold incline; fun_prop (disch := intro x; positivity)
  have j : t ∈ Ioo (incline (-1)) (incline 1) := by
    norm_num [incline]
    exact abs_lt.mp p
  obtain ⟨d,m,l⟩ := intermediate_value_Ioo (by norm_num : (-1:ℝ)≤1) c.continuousOn j
  exact ⟨d,abs_lt.mpr m,l.symm⟩

theorem Choice.den (h : Choice t d) (i : x ∈ Global.I) : 0<lin d x := by
  have y : |d*x|<1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg d) (abs_le.mpr i)).trans_lt h.small
  unfold lin
  linarith [(abs_lt.mp y).1]

theorem Choice.sq (h : Choice t d) : d^2<1 := by
  nlinarith [(abs_lt.mp h.small).1,(abs_lt.mp h.small).2]

theorem Choice.square_lt (h : Choice t d) (k : Choice u e) : d^2<e^2 ↔ |t| < |u| := by
  rw [h.eq,k.eq,incline,incline,abs_div,abs_div,abs_of_pos (by positivity : 0<1+d^2),
    abs_of_pos (by positivity : 0<1+e^2),abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
    div_lt_div_iff₀ (by positivity) (by positivity)]
  have p : 0<1-|d| * |e| := sub_pos.mpr ((mul_le_of_le_one_right
    (abs_nonneg d) k.small.le).trans_lt h.small)
  rw [← sq_abs d,← sq_abs e,sq_lt_sq₀ (abs_nonneg _) (abs_nonneg _)]
  constructor
  · intro l
    linarith [mul_pos (sub_pos.mpr l) p]
  intro l
  by_contra! r
  linarith [mul_nonneg (sub_nonneg.mpr r) p.le]

theorem Choice.image (h : Choice t d) (i : x ∈ Global.J) : mob d x ∈ Global.J := by
  have a := h.den (Ioo_subset_Icc_self i)
  obtain ⟨l,r⟩ := abs_lt.mp h.small
  unfold mob
  constructor
  · rw [lt_div_iff₀ a]
    unfold lin
    nlinarith [i.1]
  rw [div_lt_iff₀ a]
  unfold lin
  nlinarith [i.2]

theorem Choice.left (h : Choice t d) : mob d (-1)= -1 := by
  rw [mob,div_eq_iff (h.den (by unfold Global.I; norm_num)).ne',lin]
  ring

theorem Choice.right (h : Choice t d) : mob d 1=1 := by
  rw [mob,div_eq_iff (h.den (by unfold Global.I; norm_num)).ne',lin]
  ring

theorem Choice.maps (h : Choice t d) : MapsTo (mob d) Global.I Global.I := by
  intro y i
  rcases i.1.eq_or_lt with l|l
  · rw [← l,h.left]; unfold Global.I; norm_num
  rcases i.2.eq_or_lt with r|r
  · rw [r,h.right]; unfold Global.I; norm_num
  exact Ioo_subset_Icc_self (h.image ⟨l,r⟩)

theorem Choice.neg (h : Choice t d) : Choice (-t) (-d) :=
  ⟨by simpa using h.small,by rw [h.eq]; unfold incline; ring⟩

theorem Choice.inverse (h : Choice t d) (i : x ∈ Global.J) : mob (-d) (mob d x)=x := by
  rw [mob,div_eq_iff (h.neg.den (Ioo_subset_Icc_self (h.image i))).ne',lin,mob]
  field_simp [(h.den (Ioo_subset_Icc_self i)).ne']
  unfold lin
  ring

theorem Choice.bij (h : Choice t d) : BijOn (mob d) Global.J Global.J := by
  refine ⟨fun _ i => h.image i,?_,?_⟩
  · intro x i y k e
    exact (h.inverse i).symm.trans ((congrArg (mob (-d)) e).trans (h.inverse k))
  intro y i
  exact ⟨_,h.neg.image i,by simpa using h.neg.inverse i⟩

theorem lin_d (d x : ℝ) : HasDerivAt (lin d) d x :=
  (((hasDerivAt_id' x).const_mul d).const_add 1).congr_deriv (mul_one _)

theorem Choice.mob_d (h : Choice t d) (i : x ∈ Global.I) :
    HasDerivAt (mob d) (jac d x) x := by
  refine (((hasDerivAt_id' x).add_const d).fun_div (lin_d d x) (h.den i).ne').congr_deriv ?_
  unfold jac lin
  ring

#print axioms Choice.square_lt
#print axioms Choice.bij
end PC3461.Bifurcation
end
