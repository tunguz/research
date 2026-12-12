import GlobalMetric

/- Construct the actual warped metric on the regular orbit chart
from scalar data and verify its horizontal and vertical blocks. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 500000
set_option synthInstance.maxSize 4096
noncomputable section
namespace PC3461.Global
open AdSGeometry AdSJet
attribute [local instance] iF iF' iG iG'

abbrev Covector := E →L[ℝ] ℝ

def tensor : Covector →L[ℝ] Covector →L[ℝ] Form :=
  ContinuousLinearMap.smulRightL ℝ E Covector

def fiber (ω : ℝ → ℝ) (x : E) : Covector := θ + ω (ξ x) • η + r x • v

def bilinear (G P Q ω : ℝ → ℝ) (x : E) : Form :=
  G (ξ x) • (tensor v r + tensor r v - (r x)^2 • tensor v v) +
    (Q (ξ x) / G (ξ x))⁻¹ • tensor ξ ξ +
    P (ξ x) • tensor (fiber ω x) (fiber ω x) +
    (Q (ξ x) / G (ξ x) / P (ξ x)) • tensor η η

def asMetric (B : Form) : AdSGeometry.Metric where
  toFun u := (B u).toLinearMap
  map_add' u w := by apply LinearMap.ext; intro z; simp
  map_smul' c u := by apply LinearMap.ext; intro z; simp

def metricChart (G P Q ω : ℝ → ℝ) : Chart where
  G x := G (ξ x)
  g x := asMetric (bilinear G P Q ω x)
  c := 1

theorem evaluate (G P Q ω : ℝ → ℝ) (x y z : E) :
    (metricChart G P Q ω).g x y z =
      G (ξ x)*(v y*r z+r y*v z-r x^2*(v y*v z)) +
      ξ y*ξ z/(Q (ξ x)/G (ξ x)) +
      P (ξ x)*(θ y+ω (ξ x)*η y+r x*v y)*(θ z+ω (ξ x)*η z+r x*v z) +
      Q (ξ x)/G (ξ x)/P (ξ x)*η y*η z := by
  have et (a b : Covector) (y z : E) : tensor a b y z = a y * b z := rfl
  change bilinear G P Q ω x y z = _
  simp only [bilinear,add_apply,sub_apply,
    smul_apply,smul_eq_mul,et,fiber]
  ring

variable {G P Q ω : ℝ → ℝ} {K : ℝ} {x : E}

def modelSpace (h : Model K G P Q) (ω : ℝ → ℝ) : Space where
  chart := metricChart G P Q ω
  G := G
  P := P
  Q := Q
  ω := ω
  K := K
  model := h
  unit := rfl
  metric := by
    refine ⟨fun _ => rfl,?_⟩
    intro x y hy z hz
    rw [evaluate]
    simp only [(memV.mp hy).1,(memV.mp hz).1,mul_zero,zero_mul,
      add_zero,zero_add,sub_zero]
    rfl

theorem model_sym (G P Q ω : ℝ → ℝ) (x y z : E) :
    (metricChart G P Q ω).g x y z = (metricChart G P Q ω).g x z y := by
  rw [evaluate,evaluate]
  ring

private theorem positive {A p t x y z : ℝ} (pa : 0 < A) (pp : 0 < p)
    (ne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    0 < x*x/A + p*(y+t*z)*(y+t*z) + A/p*z*z := by
  rw [← sq,mul_assoc,mul_assoc (A/p),← sq,← sq]
  by_cases hz : z = 0
  · subst z
    simp only [mul_zero,add_zero,ne_eq,not_true_eq_false,or_false] at ne ⊢
    rcases ne with q | q <;> positivity
  positivity

theorem model_reg (h : Model K G P Q) (ω : ℝ → ℝ) (hx : x ∈ band) :
    Regular (metricChart G P Q ω) x := by
  have hi : ξ x ∈ J := hx
  have gp := h.pg _ (Ioo_subset_Icc_self hi)
  have pp := h.pp _ (Ioo_subset_Icc_self hi)
  have qp := h.pq _ hi
  have gd := (PositiveReduction.dif h.cg hi).differentiableAt
  refine ⟨gp,gd.comp x ξ.differentiableAt,?_,?_,?_,?_,?_,?_,?_⟩
  · intro y hy ne
    obtain ⟨vy,ry⟩ := memV.mp hy
    rw [evaluate]
    simp only [vy,mul_zero,zero_mul,add_zero,sub_zero,zero_add]
    apply positive (div_pos qp gp) pp
    by_contra! hn
    exact ne (coords vy ry hn.1 hn.2.1 hn.2.2)
  all_goals
    try intro y hy
    rw [evaluate]
    simp only [show ξ (L x) = 0 by simp [L,show ξ T = 0 from rfl,show ξ e = 0 from rfl],
      show θ (L x) = -r x by simp [L,show θ T = 0 from rfl,show θ e = 1 from rfl],
      show η (L x) = 0 by simp [L,show η T = 0 from rfl,show η e = 0 from rfl],
      show ξ M = 0 from rfl,show θ M = 0 from rfl,show η M = 0 from rfl,
      rL,vL,rM,vM,metricChart]
    try rw [(memV.mp hy).1,(memV.mp hy).2]
    ring

#print axioms evaluate
#print axioms modelSpace
#print axioms model_reg
end PC3461.Global
end
