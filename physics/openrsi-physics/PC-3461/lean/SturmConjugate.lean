import SturmCompare

/- Multiplication by B² eliminates the first derivative without a
change of independent variable. The resulting normal-form potential
splits into a multiple of B⁻¹ and a negative square. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 250000
noncomputable section
namespace PC3461.Bifurcation
open AdSResponse AdSSection Match Negative
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod
open scoped ContDiff

def shift (b : ℝ) := 10/(3*b)-16/3
def center (t x : ℝ) := t*x^2-2*x+t
def initial (b t x : ℝ) := shift b/shape t x-2*(center t x/shape t x)^2
def state₀ (t : ℝ) (f : ℝ → ℝ) (x : ℝ) := shape t x^2*f x
def state₁ (t : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  2*shape t x*speed t x*f x+shape t x^2*derivWithin f Global.I x

variable {b t x : ℝ} {f j : ℝ → ℝ}

theorem center_identity (t x : ℝ) :
    center t x^2=speed t x^2-8*t*x*shape t x := by
  unfold center speed shape
  ring

theorem weight_identity (h : Region b t) (x : ℝ) :
    2*((-2+6*warp b t x)/b)+weight b t x= -shift b-16*t*x := by
  unfold weight shift warp Kerr.G mid
  field_simp [h.pos.ne']
  ring

theorem Pair.d₀ (r : Pair b t f j) (i : x ∈ Global.J) :
    HasDerivAt (state₀ t f) (state₁ t f x) x := by
  refine (((dshape t x).fun_pow 2).fun_mul (r.diff x i).hasDerivAt).congr_deriv ?_
  rw [state₁,derivWithin_of_mem_nhds (Icc_mem_nhds i.1 i.2)]
  ring

theorem Pair.d₁ (r : Pair b t f j) (h : Region b t) (i : x ∈ Global.J) :
    HasDerivAt (state₁ t f) (-initial b t x*state₀ t f x) x := by
  have p := h.shape_pos i
  have a := ((((dshape t x).const_mul 2).fun_mul (speed_d h x)).fun_mul
    (r.diff _ i).hasDerivAt)
  have c := (r.rate _ i).fun_div ((dshape t x).fun_pow 2) (pow_ne_zero _ p.ne')
  refine ((a.fun_add c).congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [r.flux _ i,initial,state₀,div_pow,center_identity]
    have o := weight_identity h x
    linear_combination (norm := (field_simp [p.ne']; ring)) shape t x * f x * o
  filter_upwards [isOpen_Ioo.eventually_mem i] with y o
  simp only [state₁,derivWithin_of_mem_nhds (Icc_mem_nhds o.1 o.2),r.flux _ o]
  field_simp [(h.shape_pos o).ne']

theorem Regular.dirichlet (r : Regular b t f j) (h : Region b t)
    (s : ContDiffOn ℝ ∞ f Global.I) (l : (nodes f).Finite) :
    Dirichlet (initial b t) (state₀ t f) (state₁ t f) ∧ nodes (state₀ t f)=nodes f := by
  have m : nodes (state₀ t f)=nodes f := by
    ext x
    change x ∈ Global.J ∧ state₀ t f x=0 ↔ x ∈ Global.J ∧ f x=0
    exact and_congr_right fun i => by simp [state₀,(h.shape_pos i).ne']
  have d := (s.derivWithin (uniqueDiffOn_Icc (by norm_num : (-1:ℝ)<1))
    (m:=∞) (by simp)).continuousOn
  have a : ContinuousOn (state₀ t f) Global.I := by
    have := r.c
    unfold state₀ shape
    fun_prop
  have c : ContinuousOn (state₁ t f) Global.I := by
    have := r.c
    unfold state₁ shape speed
    fun_prop
  exact ⟨⟨⟨a,c,fun _ i => r.d₀ i,fun _ i => r.d₁ h i⟩,
    by simp [state₀,state₁,shape],by simp [state₀,state₁,shape],m.symm ▸ l⟩,m⟩

#print axioms Regular.dirichlet
end PC3461.Bifurcation
end
