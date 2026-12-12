import PolarRays
import PolarRegular

/- Pass from a regular orthogonal proper-distance section with
Cartesian axis charts to the smooth angular data in constant volume.
No vacuum equation or choice of rotation vector is used here. -/
open Set Filter Topology BiaxialHorizon Matrix
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
namespace PC3461.Polar

structure Input (k : Raw) where
  left : Chart k 1
  right : Chart k (-1)
  independent : left.u 0*right.u 1-left.u 1*right.u 0 ≠ 0
  smooth11 : ContDiffOn ℝ ∞ k.g11 (Ioo 0 k.L)
  smooth12 : ContDiffOn ℝ ∞ k.g12 (Ioo 0 k.L)
  smooth22 : ContDiffOn ℝ ∞ k.g22 (Ioo 0 k.L)
  smoothH : ContDiffOn ℝ ∞ k.radial (Ioo 0 k.L)
  smoothB : ∀ i, ContDiffOn ℝ ∞ (fun t => k.beta t i) (Ioo 0 k.L)
  positive : ∀ t ∈ Ioo 0 k.L, 0<k.g11 t ∧ 0<k.det t

variable {k : Raw} (i : Input k)
namespace Input

def geometry : k.Geometry :=
  ⟨i.left.axis,i.right.axis,i.independent,i.smooth11,i.smooth12,i.smooth22,
    i.smoothH,i.smoothB,i.positive⟩

def data := i.geometry.data
def beta (k : Raw) := Raw.Geometry.beta k

theorem regular : RegularSphericalData 0 k.b i.data := i.geometry.regular
theorem left_axis : RegularAxis 0 k.b 0 i.data i.left.u := i.geometry.axis_left
theorem right_axis : RegularAxis 0 k.b k.b i.data i.right.u := i.geometry.axis_right

include i in
theorem smooth_beta (j : Fin 2) :
    ContDiffOn ℝ ∞ (fun x => beta k x j) (Icc 0 k.b) := i.geometry.smooth_beta j

include i in
theorem smooth_volume : ContDiffOn ℝ ∞ k.volume (Ioo 0 k.L) := by
  rw [contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo]
  exact ⟨fun _ ht => (i.geometry.dvolume ht).differentiableAt.differentiableWithinAt,
    i.geometry.density_smooth.congr (fun _ ht => (i.geometry.dvolume ht).deriv)⟩

include i in
theorem smooth_inverse : ContDiffOn ℝ ∞ k.distance (Ioo 0 k.b) := by
  rw [contDiffOn_infty]
  intro n
  induction n with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact i.geometry.inverse_cont.mono Ioo_subset_Icc_self
  | succ n ih =>
    have q := i.geometry.density_smooth.of_le (show (n:WithTop ℕ∞) ≤ ∞ by simp)
    rw [Nat.cast_succ,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun _ hx => (i.geometry.ddistance hx).differentiableAt.differentiableWithinAt,by simp,?_⟩
    have h := q.comp ih (fun _ hx => i.geometry.inside hx)
    exact (h.inv (fun _ hx => (i.geometry.positive_density (i.geometry.inside hx)).ne')).congr
      fun _ hx => (i.geometry.ddistance hx).deriv

theorem pull {t : ℝ} (ht : t ∈ Ioo 0 k.L) (a b : ℝ) (u w : Vec) :
    let x := k.volume t
    let e := deriv k.volume t
    e*a*(e*b)/i.data.determinant x + dotProduct u ((i.data.gram x).mulVec w) =
      a*b+dotProduct u ((k.H.gram t).mulVec w) ∧
    i.data.hRadial x*(e*a)+dotProduct (beta k x) u =
      k.radial t*a+dotProduct (k.beta t) u := by
  obtain ⟨g,d,h⟩ := i.geometry.pull (Ioo_subset_Icc_self ht)
  have e : (k.density t)^2 = k.det t := Real.sq_sqrt (i.positive t ht).2.le
  dsimp only [data,beta]
  rw [g,d,h,(i.geometry.dvolume ht).deriv,← mul_assoc (i.geometry.data.hRadial _),i.geometry.radial_pull ht]
  refine ⟨?_,rfl⟩
  rw [add_left_inj,div_eq_iff (i.positive t ht).2.ne',← e]
  ring

theorem rotated {v : Vec} (hv : v ≠ 0) :
    ∃ M : Mat, M.det=1 ∧ (∀ j, M j 0=v j) ∧
      RegularSphericalData 0 k.b (change M i.data) ∧
      RegularAxis 0 k.b 0 (change M i.data) (M⁻¹ *ᵥ i.left.u) ∧
      RegularAxis 0 k.b k.b (change M i.data) (M⁻¹ *ᵥ i.right.u) := by
  obtain ⟨M,h,e⟩ := rotate hv
  exact ⟨M,h,e,Polar.regular h i.regular,axis h i.regular.determinant_zero.1 i.left_axis,
    axis h i.regular.determinant_zero.2 i.right_axis⟩
end Input

theorem reduce :
    0<k.b ∧ StrictMonoOn k.volume (Icc 0 k.L) ∧
    (k.volume '' Icc 0 k.L = Icc 0 k.b) ∧ (k.volume '' Ioo 0 k.L = Ioo 0 k.b) ∧
    ContDiffOn ℝ ∞ k.volume (Ioo 0 k.L) ∧ ContDiffOn ℝ ∞ k.distance (Ioo 0 k.b) ∧
    RegularSphericalData 0 k.b i.data ∧
    RegularAxis 0 k.b 0 i.data i.left.u ∧ RegularAxis 0 k.b k.b i.data i.right.u ∧
    (∀ j, ContDiffOn ℝ ∞ (fun x => Input.beta k x j) (Icc 0 k.b)) ∧
    (∀ t ∈ Icc 0 k.L, i.data.gram (k.volume t) = k.H.gram t ∧
      i.data.determinant (k.volume t) = k.det t ∧ Input.beta k (k.volume t) = k.beta t) ∧
    ∀ t ∈ Ioo 0 k.L, HasDerivAt k.volume (Real.sqrt (k.det t)) t ∧
      i.data.hRadial (k.volume t)*Real.sqrt (k.det t) = k.radial t :=
  ⟨i.geometry.ordered,i.geometry.strict,i.geometry.closed_image,i.geometry.open_image,
    i.smooth_volume,i.smooth_inverse,i.regular,i.left_axis,i.right_axis,i.smooth_beta,
    fun _ ht => i.geometry.pull ht,fun _ ht => ⟨i.geometry.dvolume ht,i.geometry.radial_pull ht⟩⟩

#print axioms Input.regular
#print axioms Input.smooth_inverse
#print axioms Input.pull
#print axioms Input.rotated
#print axioms reduce
end PC3461.Polar
end
