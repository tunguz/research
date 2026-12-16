import PositiveGlobalScale
import LensInterval

/-! Intrinsic recovery of the affine warp on the full regular orbit
chart, without assuming the comparison respects either Killing field. -/
open Set Filter Topology BiaxialHorizon
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace PC3461.PositiveGlobal

abbrev Point := ℝ × ℝ × ℝ
local notation "I" => Icc (-1:ℝ) 1
local notation "J" => Ioo (-1:ℝ) 1

def metric (d : OrbitData) (x : ℝ) (u v : Point) :=
  u.1*v.1 / d.determinant x + d.g11 x*u.2.1*v.2.1 +
    d.g12 x*(u.2.1*v.2.2+u.2.2*v.2.1) + d.g22 x*u.2.2*v.2.2

def form (d : OrbitData) (x : ℝ) (v : Point) :=
  d.hRadial x * v.1 + d.hAngular x 0 * v.2.1 + d.hAngular x 1 * v.2.2

def dual (d : OrbitData) (x : ℝ) : Point :=
  (d.determinant x * d.hRadial x, (d.gamma x)⁻¹, 0)

def invariant (Λ : ℝ) (d : OrbitData) (x : ℝ) := Λ + form d x (dual d x)

def onChart (d e : OrbitData) (f : Point → Point) (x : Point) : Prop :=
  x.1 ∈ J ∧ (f x).1 ∈ J ∧ DifferentiableAt ℝ f x ∧
    Function.Surjective (fderiv ℝ f x) ∧
    (∀ u v : Point, metric e (f x).1 (fderiv ℝ f x u) (fderiv ℝ f x v) =
      metric d x.1 u v) ∧
    ∀ u : Point, form e (f x).1 (fderiv ℝ f x u) = form d x.1 u

variable {d e : OrbitData} {f : Point → Point} {Λ m a c x : ℝ} {p : Point}

theorem metric_dual (h : RegularSphericalData (-1) 1 d) (hx : x ∈ J) (u : Point) :
    metric d x (dual d x) u = form d x u := by
  have hn := (h.angular_positive _ hx).2.ne'
  have hg := (h.gamma_positive _ (Ioo_subset_Icc_self hx)).ne'
  simp [metric,dual,form,OrbitData.hAngular,OrbitData.gram]
  field_simp

theorem invariant_eq (r : RegularSphericalData (-1) 1 d)
    (t : RegularSphericalData (-1) 1 e) (h : onChart d e f p) (L : ℝ) :
    invariant L d p.1 = invariant L e (f p).1 := by
  obtain ⟨u,hu⟩ := h.2.2.2.1 (dual e (f p).1)
  have sym (z w : Point) : metric d p.1 z w = metric d p.1 w z := by unfold metric; ring
  unfold invariant
  rw [← h.2.2.2.2.2,← metric_dual t h.2.1,← hu,h.2.2.2.2.1,sym,
    metric_dual r h.1,← h.2.2.2.2.2 u,hu]

def numerator (Λ m a c : ℝ) := Λ*a^2 + 2*c*m + 3*Λ*m^2

theorem num_pos (hl : 0 < Λ) (q : Positive.Profile Λ m a c d) :
    0 < numerator Λ m a c := by
  have hm := (abs_nonneg a).trans_lt q.positive
  unfold numerator
  nlinarith [mul_pos hm q.rotating,mul_pos hl (sq_pos_of_pos hm),
    mul_nonneg hl.le (sq_nonneg a)]

theorem norm_formula (r : RegularSphericalData (-1) 1 d)
    (q : Positive.Profile Λ m a c d) (hx : x ∈ J) :
    invariant Λ d x = numerator Λ m a c / (d.gamma x)^2 := by
  have hi := Ioo_subset_Icc_self hx
  have hg := (r.gamma_positive _ hi).ne'
  have he : d.gamma =ᶠ[𝓝 x] fun y => m+a*y := by
    filter_upwards [Icc_mem_nhds hx.1 hx.2] with y hy using q.warp hy
  have hd : deriv d.gamma x = a := by rw [he.deriv_eq,deriv_const_add,deriv_const_mul_id]
  have eq : d.determinant x * a^2 + d.g11 x + Λ * d.gamma x ^ 2 = numerator Λ m a c := by
    apply mul_left_cancel₀ hg
    rw [mul_add,mul_add,← mul_assoc (d.gamma x) (d.determinant x),q.radial _ hi,
      q.angular _ hi,q.warp hi]
    unfold numerator
    ring
  simp [invariant,form,dual,OrbitData.hRadial,OrbitData.hAngular,OrbitData.gram,hd,← eq]
  field_simp
  ring

theorem interval_profile (r : RegularSphericalData (-1) 1 d)
    (q : Positive.Profile Λ m a c d) : LensInterval.Profile d.determinant := by
  refine ⟨(PositiveReduction.smoothD r).continuousOn,?_,
    fun z hz => (r.angular_positive _ hz).2,r.determinant_zero.1,r.determinant_zero.2⟩
  intro z hz
  have ha : AnalyticAt ℝ (fun y : ℝ => m+a*y) z := by fun_prop
  have hg : m + a*z ≠ 0 := by
    rw [← show d.gamma z = m + a*z from q.warp (Ioo_subset_Icc_self hz)]
    exact (r.gamma_positive z (Ioo_subset_Icc_self hz)).ne'
  have hn : AnalyticAt ℝ (fun y : ℝ => (1-y^2)*(c+3*Λ*m+Λ*a*y)) z := by fun_prop
  apply (hn.div ha hg).congr
  filter_upwards [Icc_mem_nhds hz.1 hz.2] with y hy
  simp only [Pi.div_apply,← q.warp hy,← q.radial y hy]
  exact mul_div_cancel_left₀ _ (r.gamma_positive _ hy).ne'

#print axioms invariant_eq
#print axioms norm_formula
#print axioms interval_profile
end PC3461.PositiveGlobal
end
