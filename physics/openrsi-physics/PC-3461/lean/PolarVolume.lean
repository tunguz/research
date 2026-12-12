import PolarData

/- The volume parameter is obtained by integrating the true angular
density. It is strictly increasing up to the endpoints, although its
proper-distance derivative vanishes there. -/
open Set Filter Topology BiaxialHorizon
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
namespace PC3461.Polar.Raw
variable {k : Raw} {s x t : ℝ} {f : ℝ → ℝ}
namespace Geometry
variable (g : k.Geometry)

structure Good (f : ℝ → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ f (Ioo 0 k.L)
  left : EvenRay g.left.R (k.reflect 1 f)
  right : EvenRay g.right.R (k.reflect (-1) f)

theorem good11 : g.Good k.g11 := ⟨g.smooth11,g.left.h11,g.right.h11⟩
theorem good12 : g.Good k.g12 := ⟨g.smooth12,g.left.h12,g.right.h12⟩
theorem good22 : g.Good k.g22 := ⟨g.smooth22,g.left.h22,g.right.h22⟩
theorem goodB (i : Fin 2) : g.Good (fun t => k.beta t i) :=
  ⟨g.smoothB i,g.left.hb i,g.right.hb i⟩

theorem goodD : g.Good k.det := by
  have dh := (g.smooth11.mul g.smooth22).sub (g.smooth12.pow 2)
  have he (s : ℝ) (a : k.Axis s) : EvenRay a.R (k.reflect s k.det) := by
    have h := (a.h11.mul a.h22).sub (a.h12.mul a.h12)
    change EvenRay a.R (fun x => k.reflect s k.g11 x*k.reflect s k.g22 x-(k.reflect s k.g12 x)^2)
    simpa only [sq] using h
  exact ⟨dh,he 1 g.left,he (-1) g.right⟩

theorem Good.cont {g : k.Geometry} (h : g.Good f) : ContinuousOn f (Icc 0 k.L) := by
  rintro y ⟨a,b⟩
  rcases a.eq_or_lt with rfl|a
  · have c := h.left.smooth.continuousOn.continuousAt
      (isOpen_Ioo.mem_nhds (zero_in g.left.pos))
    refine c.continuousWithinAt.congr ?_ (by simp)
    intro t ht
    simp [reflect,abs_of_nonneg ht.1]
  rcases b.eq_or_lt with rfl|b
  · have c := h.right.smooth.continuousOn.continuousAt
      (isOpen_Ioo.mem_nhds (zero_in g.right.pos))
    have q : ContinuousAt (fun t => k.L-t) k.L := by fun_prop
    have e : ContinuousAt (fun t => k.reflect (-1) f (k.L-t)) k.L := by
      exact (show ContinuousAt (k.reflect (-1) f) (k.L-k.L) by simpa).comp q
    refine e.continuousWithinAt.congr ?_ (by simp)
    intro t ht
    simp [reflect,abs_of_nonneg (sub_nonneg.mpr ht.2)]
  exact (h.smooth.continuousOn.continuousAt (isOpen_Ioo.mem_nhds ⟨a,b⟩)).continuousWithinAt

include g
theorem length : 0 < k.L := g.left.length
theorem density_cont : ContinuousOn k.density (Icc 0 k.L) :=
  Real.continuous_sqrt.comp_continuousOn g.goodD.cont

theorem density_smooth : ContDiffOn ℝ ∞ k.density (Ioo 0 k.L) :=
  (g.goodD.smooth.sqrt (fun _ ht => (g.positive _ ht).2.ne'))

theorem positive_density (ht : t ∈ Ioo 0 k.L) : 0 < k.density t :=
  Real.sqrt_pos.mpr (g.positive t ht).2

theorem volume_cont : ContinuousOn k.volume (Icc 0 k.L) := by
  have h : IntervalIntegrable k.density MeasureTheory.volume 0 k.L :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le g.length.le]; exact g.density_cont)
  simpa only [uIcc_of_le g.length.le] using! intervalIntegral.continuousOn_primitive_interval' h left_mem_uIcc

theorem dvolume (ht : t ∈ Ioo 0 k.L) : HasDerivAt k.volume (k.density t) t := by
  have q := g.density_cont.continuousAt (Icc_mem_nhds ht.1 ht.2)
  have h : IntervalIntegrable k.density MeasureTheory.volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht.1.le]
    exact g.density_cont.mono (Icc_subset_Icc le_rfl ht.2.le)
  exact intervalIntegral.integral_hasDerivAt_right h
    (g.density_smooth.continuousOn.stronglyMeasurableAtFilter isOpen_Ioo _ ht) q

theorem strict : StrictMonoOn k.volume (Icc 0 k.L) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) g.volume_cont
  rw [interior_Icc]
  intro t ht
  rw [(g.dvolume ht).deriv]
  exact g.positive_density ht

omit g in
@[simp] theorem start (k : Raw) : k.volume 0 = 0 := by simp [volume]

theorem ordered : 0 < k.b := by
  simpa only [start,b] using g.strict (left_mem_Icc.mpr g.length.le)
    (right_mem_Icc.mpr g.length.le) g.length

theorem closed_image : k.volume '' Icc 0 k.L = Icc 0 k.b := by
  rw [g.volume_cont.image_Icc_of_monotoneOn g.length.le g.strict.monotoneOn,start,b]
theorem open_image : k.volume '' Ioo 0 k.L = Ioo 0 k.b := by
  rw [g.volume_cont.image_Ioo_of_strictMonoOn g.length.le g.strict,start,b]

theorem inverse (ht : t ∈ Icc 0 k.L) : k.distance (k.volume t) = t :=
  g.strict.injOn.leftInvOn_invFunOn ht

theorem covers (hx : x ∈ Icc 0 k.b) : k.distance x ∈ Icc 0 k.L ∧ k.volume (k.distance x) = x := by
  rw [← g.closed_image] at hx
  obtain ⟨t,ht,rfl⟩ := hx
  rw [g.inverse ht]
  exact ⟨ht,rfl⟩

theorem inside (hx : x ∈ Ioo 0 k.b) : k.distance x ∈ Ioo 0 k.L := by
  rw [← g.open_image] at hx
  obtain ⟨t,ht,rfl⟩ := hx
  rw [g.inverse (Ioo_subset_Icc_self ht)]
  exact ht

theorem at_left : k.distance 0 = 0 := by
  simpa using g.inverse (left_mem_Icc.mpr g.length.le)
theorem at_right : k.distance k.b = k.L := g.inverse (right_mem_Icc.mpr g.length.le)

#print axioms dvolume
#print axioms strict
#print axioms inverse
#print axioms inside
end Geometry
end PC3461.Polar.Raw
end
