import ActionLine

/- Oriented Euclidean tangent coordinates. A frame with a prescribed
nonzero first direction makes its normal plane an actual complex line. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace PC3461.Action

def dot (u v : T) :=
  u.1*v.1+u.2.re*v.2.re+u.2.im*v.2.im
def cross (u v : T) : T :=
  (u.2.re*v.2.im-u.2.im*v.2.re,
    ⟨u.2.im*v.1-u.1*v.2.im,u.1*v.2.re-u.2.re*v.1⟩)
def size (u : T) := Real.sqrt (dot u u)

theorem dot_comm (u v : T) : dot u v = dot v u := by unfold dot; ring
theorem dot_add (u v w : T) : dot u (v+w) = dot u v+dot u w := by simp [dot]; ring
theorem dot_smul (u v : T) (c : ℝ) : dot u (c • v) = c*dot u v := by simp [dot]; ring
theorem dot_smul' (u v : T) (c : ℝ) : dot (c • u) v = c*dot u v := by
  rw [dot_comm,dot_smul,dot_comm]
theorem dot_sq (u : T) : dot u u = u.1^2+u.2.re^2+u.2.im^2 := by simp [dot,sq]
theorem nonneg (u : T) : 0 ≤ dot u u := by rw [dot_sq]; positivity
theorem dot_pos {u : T} (h : u ≠ 0) : 0 < dot u u := by
  by_contra! e
  rw [dot_sq] at e
  apply h
  have a := sq_nonneg u.1
  have b := sq_nonneg u.2.re
  have c := sq_nonneg u.2.im
  refine Prod.ext (sq_eq_zero_iff.mp (by linarith : u.1^2 = 0)) (Complex.ext ?_ ?_)
  · exact sq_eq_zero_iff.mp (by linarith : u.2.re^2 = 0)
  exact sq_eq_zero_iff.mp (by linarith : u.2.im^2 = 0)

theorem cross_left (u v : T) : dot u (cross u v) = 0 := by simp [dot,cross]; ring
theorem cross_right (u v : T) : dot v (cross u v) = 0 := by simp [dot,cross]; ring
theorem cross_norm (u v : T) :
    dot (cross u v) (cross u v) = dot u u*dot v v-dot u v^2 := by simp [dot,cross]; ring
theorem cross_add (u v w : T) : cross u (v+w) = cross u v+cross u w := by
  apply Prod.ext <;> try apply Complex.ext
  all_goals simp [cross]; ring
theorem cross_smul (u v : T) (c : ℝ) : cross u (c • v) = c • cross u v := by
  apply Prod.ext <;> try apply Complex.ext
  all_goals simp [cross]; ring
theorem cross_cross (u v : T) : cross u (cross u v) = dot u v • u-dot u u • v := by
  apply Prod.ext <;> try apply Complex.ext
  all_goals simp [dot,cross]; ring

def unit (u : T) := (size u)⁻¹ • u
theorem size_pos {u : T} (h : u ≠ 0) : 0 < size u := Real.sqrt_pos.mpr (dot_pos h)
theorem size_unit {u : T} (h : u ≠ 0) : size u • unit u = u := smul_inv_smul₀ (size_pos h).ne' _
theorem unit_norm {u : T} (h : u ≠ 0) : dot (unit u) (unit u) = 1 := by
  rw [unit,dot_smul',dot_smul,← mul_assoc,← sq,inv_pow,size,Real.sq_sqrt (nonneg _),
    inv_mul_cancel₀ (dot_pos h).ne']

theorem perpendicular {u : T} (hu : dot u u = 1) : ∃ v : T, dot v v = 1 ∧ dot u v = 0 := by
  have e : ∃ w : T, cross u w ≠ 0 := by
    by_contra! h
    have p := h (1,0)
    have q := h (0,1)
    simp [cross,Complex.ext_iff] at p q
    simp [dot,p,q] at hu
  obtain ⟨w,h⟩ := e
  exact ⟨unit (cross u w),unit_norm h,by rw [unit,dot_smul,cross_left,mul_zero]⟩

structure Frame where
  e : T
  f : T
  ee : dot e e = 1
  ff : dot f f = 1
  ef : dot e f = 0

namespace Frame
variable (a : Frame)
def g := cross a.e a.f
theorem eg : dot a.e a.g = 0 := cross_left _ _
theorem fg : dot a.f a.g = 0 := cross_right _ _
theorem gg : dot a.g a.g = 1 := by rw [g,cross_norm,a.ee,a.ff,a.ef]; norm_num

def combine : Endo :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => x.1 • a.e+x.2.re • a.f+x.2.im • a.g
      map_add' := by intros; simp [add_smul]; abel
      map_smul' := by intros; simp [smul_smul] }

theorem combine_eq (x : T) : a.combine x = x.1 • a.e+x.2.re • a.f+x.2.im • a.g := rfl

theorem rows (x : T) :
    dot a.e (a.combine x) = x.1 ∧ dot a.f (a.combine x) = x.2.re ∧
      dot a.g (a.combine x) = x.2.im := by
  simp [combine_eq,dot_add,dot_smul,a.ee,a.ff,a.gg,a.ef,a.eg,a.fg,
    show dot a.f a.e = 0 from (dot_comm _ _).trans a.ef,
    show dot a.g a.e = 0 from (dot_comm _ _).trans a.eg,
    show dot a.g a.f = 0 from (dot_comm _ _).trans a.fg]

theorem bijective : Function.Bijective a.combine := by
  have e : Function.Injective a.combine := by
    intro x y h
    obtain ⟨u,v,w⟩ := a.rows x
    rw [h] at u v w
    obtain ⟨i,j,k⟩ := a.rows y
    exact Prod.ext (u.symm.trans i) (Complex.ext (v.symm.trans j) (w.symm.trans k))
  exact ⟨e,LinearMap.surjective_of_injective (f:=a.combine.toLinearMap) e⟩

theorem norm (x : T) : dot (a.combine x) (a.combine x) = dot x x := by
  rw [a.combine_eq x]
  have r := a.rows x
  rw [a.combine_eq] at r
  rw [dot_add,dot_add,dot_smul,dot_smul,dot_smul,dot_comm _ a.e,dot_comm _ a.f,dot_comm _ a.g,
    r.1,r.2.1,r.2.2,dot]

theorem along (r : ℝ) : a.combine (r,0) = r • a.e := by simp [a.combine_eq]
theorem normal (z : ℂ) : a.combine (0,z) = z.re • a.f+z.im • a.g := by simp [a.combine_eq]
theorem axis (x : T) : dot a.e (a.combine x) = x.1 := (a.rows x).1

theorem exists_frame {x : T} (h : x ≠ 0) : ∃ a : Frame, x = size x • a.e := by
  obtain ⟨f,hf,k⟩ := perpendicular (unit_norm h)
  exact ⟨⟨unit x,f,unit_norm h,hf,k⟩,(size_unit h).symm⟩

#print axioms bijective
#print axioms norm
#print axioms exists_frame
end Frame
end PC3461.Action
end
