import PolarEven

/- Proper-distance input. The primitive unit generators are measured
in the same real Killing basis as the angular Gram matrix. The
geodesic distance τ increases from the left axis to the right. -/
open Set Filter Topology BiaxialHorizon
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace PC3461.Polar

structure Raw where
  L : ℝ
  g11 : ℝ → ℝ
  g12 : ℝ → ℝ
  g22 : ℝ → ℝ
  radial : ℝ → ℝ
  beta : ℝ → Vec

namespace Raw
variable (k : Raw)
def H : OrbitData := ⟨fun _ => 1,k.g11,k.g12,k.g22⟩
def det := k.H.determinant
def density (t : ℝ) := Real.sqrt (k.det t)
def volume (t : ℝ) := ∫ u in (0:ℝ)..t, k.density u
def b := k.volume k.L
def distance := Function.invFunOn k.volume (Icc 0 k.L)
def ray (s t : ℝ) := (1-s)*k.L/2+s*t
def reflect (s : ℝ) (f : ℝ → ℝ) (t : ℝ) := f (k.ray s |t|)

structure Axis (s : ℝ) where
  u : Vec
  R : ℝ
  sign : s^2=1
  pos : 0<R
  small : R<k.L
  h11 : EvenRay R (k.reflect s k.g11)
  h12 : EvenRay R (k.reflect s k.g12)
  h22 : EvenRay R (k.reflect s k.g22)
  hb : ∀ i, EvenRay R (k.reflect s (fun t => k.beta t i))
  h : ℝ → ℝ
  odd : OddRay R h
  radial : ∀ t ∈ Ico 0 R, k.radial (k.ray s t) = h t
  D : ℝ → ℝ
  D_even : EvenRay R D
  D_pos : ∀ t ∈ ball R, 0 < D t
  D_eq : ∀ t ∈ Ico 0 R, k.det (k.ray s t) = t^2*D t
  N : ℝ → ℝ
  N_even : EvenRay R N
  N_unit : N 0 = 1
  N_eq : ∀ t ∈ Ico 0 R, k.H.axisNormSquared u (k.ray s t) = t^2*N t
  trace : 0 < k.g11 (k.ray s 0)+k.g22 (k.ray s 0)
  collapse : (k.H.gram (k.ray s 0)).mulVec u = 0

structure Geometry where
  left : k.Axis 1
  right : k.Axis (-1)
  independent : left.u 0*right.u 1-left.u 1*right.u 0 ≠ 0
  smooth11 : ContDiffOn ℝ ∞ k.g11 (Ioo 0 k.L)
  smooth12 : ContDiffOn ℝ ∞ k.g12 (Ioo 0 k.L)
  smooth22 : ContDiffOn ℝ ∞ k.g22 (Ioo 0 k.L)
  smoothH : ContDiffOn ℝ ∞ k.radial (Ioo 0 k.L)
  smoothB : ∀ i, ContDiffOn ℝ ∞ (fun t => k.beta t i) (Ioo 0 k.L)
  positive : ∀ t ∈ Ioo 0 k.L, 0<k.g11 t ∧ 0<k.det t

@[simp] theorem ray_left (t : ℝ) : k.ray 1 t = t := by simp [ray]
@[simp] theorem ray_right (t : ℝ) : k.ray (-1) t = k.L-t := by unfold ray; ring
@[simp] theorem ref_zero (s : ℝ) (f : ℝ → ℝ) : k.reflect s f 0 = f (k.ray s 0) :=
  by simp [reflect]

variable {k} {s t : ℝ}

namespace Axis
variable (a : k.Axis s)

include a in
theorem length : 0<k.L := a.pos.trans a.small

theorem center : (0:ℝ) ∈ Ico 0 a.R := ⟨le_rfl,a.pos⟩

theorem interior (ht : t ∈ Ioo 0 a.R) : k.ray s t ∈ Ioo 0 k.L := by
  rcases sq_eq_one_iff.mp a.sign with rfl|rfl
  · rw [ray_left]
    exact ⟨ht.1,ht.2.trans a.small⟩
  rw [ray_right]
  exact ⟨sub_pos.mpr (ht.2.trans a.small),sub_lt_self _ ht.1⟩

theorem volume_rate (ht : t ∈ Ico 0 a.R) : k.density (k.ray s t) = t*Real.sqrt (a.D t) := by
  rw [density,a.D_eq _ ht,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ht.1]

include a in
theorem at_axis : k.det (k.ray s 0) = 0 := by rw [a.D_eq _ a.center]; ring

theorem dRay (k : Raw) (s x : ℝ) : HasDerivAt (k.ray s) s x := by
  exact (((hasDerivAt_id' x).const_mul s).const_add ((1-s)*k.L/2)).congr_deriv (mul_one s)

#print axioms at_axis
end Axis
end Raw
end PC3461.Polar
end
