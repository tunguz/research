import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- One order, angular level and sign. F excludes the affine endpoints.
The continuation path and uniqueness at each central ratio are inputs.
No monotonicity or regularity of the path is assumed. -/
set_option autoImplicit false
open Set
noncomputable section
namespace PC3461.Projection.Strip

variable {Ω : Type*} [TopologicalSpace Ω] {F : Set Ω} {r : Ω → ℝ}
    {path : ℝ → Ω} {p : Ω} {w : ℝ}

structure Data (F : Set Ω) (r : Ω → ℝ) (path : ℝ → Ω) (w : ℝ) : Prop where
  curve : ContinuousOn path (Icc 0 1)
  interior : MapsTo path (Ioo 0 1) F
  ratio : ContinuousOn (r ∘ path) (Icc 0 1)
  left : r (path 0) < -w
  right : w < r (path 1)
  unique : ∀ x ∈ F, ∀ y ∈ F, |r x| ≤ w → r y = r x → y = x

theorem onPath (D : Data F r path w) (hp : p ∈ F) (hw : |r p| ≤ w) :
    p ∈ path '' Ioo (0:ℝ) 1 := by
  have hl := D.left.trans_le (abs_le.mp hw).1
  have hr := (abs_le.mp hw).2.trans_lt D.right
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc zero_le_one D.ratio
    (show r p ∈ Icc (r (path 0)) (r (path 1)) from ⟨hl.le,hr.le⟩)
  change r (path t) = r p at he
  have ht' : t ∈ Ioo (0:ℝ) 1 := by
    constructor
    · exact lt_of_le_of_ne ht.1 (fun h => hl.ne (by rw [h,he]))
    · exact lt_of_le_of_ne ht.2 (fun h => hr.ne (by rw [← h,he]))
  exact ⟨t,ht',D.unique p hp _ (D.interior ht') hw he⟩

theorem attached (D : Data F r path w) (hp : p ∈ F) (hw : |r p| ≤ w) :
    path '' Icc (0:ℝ) 1 ⊆ closure (pathComponentIn F p) := by
  have hi : Ioo (0:ℝ) 1 ⊆ Icc 0 1 := Ioo_subset_Icc_self
  have hc := (convex_Ioo (0:ℝ) 1).isPathConnected (nonempty_Ioo.mpr zero_lt_one)
  have him := hc.image' (D.curve.mono hi)
  have hp' := onPath D hp hw
  rintro _ ⟨a,ha,rfl⟩
  apply ((D.curve a ha).mono hi).mem_closure
  · rw [closure_Ioo zero_ne_one]
    exact ha
  · intro t ht
    exact (him.joinedIn _ hp' _ ⟨t,ht,rfl⟩).mono D.interior.image_subset

theorem detached (D : Data F r path w) (hp : p ∈ F)
    (miss : path 0 ∉ closure (pathComponentIn F p)) : w < |r p| := by
  by_contra! le
  exact miss (attached D hp le ⟨0, left_mem_Icc.mpr zero_le_one, rfl⟩)

/-- Homogeneous angular constant divided by 32/729 at m=(1+x)/3. -/
def hom (x : ℝ) : ℝ := (1+x)^3*(1-x/2)^2*(1-2*x)

theorem deficit {x : ℝ} (hx : |x| ≤ 1/2) :
    2*x^2 ≤ 1-hom x ∧ 1-hom x ≤ 6*x^2 := by
  have a := (abs_le.mp hx).1
  have b := (abs_le.mp hx).2
  have c : x^2 ≤ 1/4 := by nlinarith [mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr a)]
  have d : -(1/8) ≤ x^3 ∧ x^3 ≤ 1/8 := by
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr a) (sq_nonneg x)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr b) (sq_nonneg x)]
  have e : x^4 ≤ 1/16 := by nlinarith [mul_nonneg (sub_nonneg.mpr c) (sq_nonneg x)]
  let P := 15/4+7/4*x-9/4*x^2-3/4*x^3+x^4/2
  have id : 1-hom x = P*x^2 := by unfold hom P; ring
  have bound : 2 ≤ P ∧ P ≤ 6 := by
    unfold P
    constructor <;> linarith only [a,b,c,d.1,d.2,e,sq_nonneg x,sq_nonneg (x^2),
      show (x^2)^2 = x^4 by ring]
  rw [id]
  exact ⟨mul_le_mul_of_nonneg_right bound.1 (sq_nonneg x),
    mul_le_mul_of_nonneg_right bound.2 (sq_nonneg x)⟩

theorem belowSeed {x b : ℝ} (hx : |x| ≤ 1/2) (hb : |b| ≤ 1/2)
    (big : 2*|b| < x) : hom x < hom (-b) := by
  have a := (deficit hx).1
  have c := (deficit (x := -b) (by rwa [abs_neg])).2
  have d : (2*|b|)^2 < x^2 := (sq_lt_sq₀ (by positivity) (by linarith [abs_nonneg b])).mpr big
  nlinarith [sq_abs b]

#print axioms onPath
#print axioms attached
#print axioms detached
#print axioms deficit
#print axioms belowSeed
end PC3461.Projection.Strip
