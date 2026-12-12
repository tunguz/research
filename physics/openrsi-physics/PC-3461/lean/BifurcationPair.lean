import BifurcationWave

/- The conserved alternating product for the scalar mode equation,
including its change under a variation of the Kerr parameter. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 250000
noncomputable section
namespace PC3461.Bifurcation
open AdSResponse AdSSection Match Negative
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod

structure Pair (b t : ℝ) (f j : ℝ → ℝ) : Prop where
  diff : ∀ x ∈ Global.J, DifferentiableAt ℝ f x
  flux : ∀ x ∈ Global.J, j x=shape t x^4 * deriv f x
  rate : ∀ x ∈ Global.J, HasDerivAt j (weight b t x * shape t x^3 * f x) x

def cross (f j g k : ℝ → ℝ) (x : ℝ) := f x*k x-j x*g x
def reflect (g : ℝ → ℝ) (x : ℝ) := g (-x)
def opposite (k : ℝ → ℝ) (x : ℝ) := -k (-x)
def wr (b t : ℝ) := cross (wave b t 1) (current b t 1)
  (reflect (wave b (-t) (otherSlope t))) (opposite (current b (-t) (otherSlope t)))
def compare (b t κ c : ℝ) := cross (wave b t κ) (current b t κ)
  (wave c t κ) (current c t κ)

variable {b c t κ x y : ℝ} {f j g k : ℝ → ℝ}

theorem Region.pair (h : Region b t) (p : 0<κ) :
    Pair b t (wave b t κ) (current b t κ) :=
  ⟨fun _ i => (wave_analytic h p i).differentiableAt,
    fun _ i => current_val h p i,fun _ i => current_d h p i⟩

theorem neg_in (i : x ∈ Global.J) : -x ∈ Global.J := by
  constructor <;> linarith [i.1,i.2]

theorem Pair.flip (h : Pair b (-t) g k) :
    Pair b t (reflect g) (opposite k) := by
  have d (y : ℝ) (i : y ∈ Global.J) :
      HasDerivAt (reflect g) (deriv g (-y)* -1) y :=
    (h.diff _ (neg_in i)).hasDerivAt.comp y (hasDerivAt_id' y).neg
  refine ⟨fun y i => (d y i).differentiableAt,?_,?_⟩
  · intro y i
    rw [opposite,h.flux _ (neg_in i),shape_neg,(d y i).deriv]
    ring
  intro y i
  refine ((h.rate _ (neg_in i)).comp y (hasDerivAt_id' y).neg).neg.congr_deriv ?_
  rw [weight_neg,shape_neg,reflect]
  ring

theorem cross_rate (h : Pair b t f j) (l : Pair c t g k) (i : x ∈ Global.J) :
    HasDerivAt (cross f j g k)
      ((weight c t x-weight b t x)*shape t x^3*f x*g x) x := by
  refine (((h.diff _ i).hasDerivAt.fun_mul (l.rate _ i)).fun_sub
    ((h.rate _ i).fun_mul (l.diff _ i).hasDerivAt)).congr_deriv ?_
  rw [h.flux _ i,l.flux _ i]
  ring

theorem cross_same (h : Pair b t f j) (l : Pair b t g k)
    (i : x ∈ Global.J) (o : y ∈ Global.J) :
    cross f j g k x=cross f j g k y := by
  have d (z : ℝ) (p : z ∈ Global.J) : HasDerivAt (cross f j g k) 0 z := by
    simpa using cross_rate h l p
  exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun z p => (d z p).differentiableAt.differentiableWithinAt)
    (fun z p => (d z p).deriv) i o

theorem wr_same (h : Region b t) (i : x ∈ Global.J) (o : y ∈ Global.J) :
    wr b t x=wr b t y :=
  cross_same (h.pair zero_lt_one) (h.symmetric.pair h.slope).flip i o

theorem compare_rate (h : Region b t) (l : Region c t) (p : 0<κ)
    (i : x ∈ Global.J) :
    HasDerivAt (compare b t κ c)
      ((c-b)* (10/(3*c*b)*shape t x^3*wave b t κ x*wave c t κ x)) x := by
  refine (cross_rate (h.pair p) (l.pair p) i).congr_deriv ?_
  unfold weight warp Kerr.G mid
  field_simp [h.pos.ne',l.pos.ne']
  ring

#print axioms wr_same
#print axioms compare_rate
end PC3461.Bifurcation
end
