import PolarVolume

/- The proper-distance inverse is continuous on the closed interval
and differentiable on the regular part. Smooth even profiles handle
its apparent singular derivatives at the two endpoints. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
namespace PC3461.Polar.Raw.Geometry
variable {k : Raw} (g : k.Geometry) {x : ℝ} {f : ℝ → ℝ}

include g
theorem inverse_strict : StrictMonoOn k.distance (Icc 0 k.b) := by
  intro x hx y hy h
  rw [← g.strict.lt_iff_lt (g.covers hx).1 (g.covers hy).1,
    (g.covers hx).2,(g.covers hy).2]
  exact h

theorem inverse_image : k.distance '' Icc 0 k.b = Icc 0 k.L := by
  rw [← g.closed_image,image_image]
  exact image_congr (show EqOn (k.distance ∘ k.volume) id (Icc 0 k.L) from
    fun _ ht => g.inverse ht) |>.trans (image_id _)

theorem inverse_cont : ContinuousOn k.distance (Icc 0 k.b) := by
  rintro x ⟨a,b⟩
  rcases a.eq_or_lt with e|a
  · subst x
    apply ContinuousWithinAt.mono _ Icc_subset_Ici_self
    apply g.inverse_strict.continuousWithinAt_right_of_image_mem_nhdsWithin
      (Icc_mem_nhdsGE g.ordered)
    rw [g.inverse_image,g.at_left]
    exact Icc_mem_nhdsGE g.length
  rcases b.eq_or_lt with e|b
  · subst x
    apply ContinuousWithinAt.mono _ Icc_subset_Iic_self
    apply g.inverse_strict.continuousWithinAt_left_of_image_mem_nhdsWithin
      (Icc_mem_nhdsLE g.ordered)
    rw [g.inverse_image,g.at_right]
    exact Icc_mem_nhdsLE g.length
  have h := g.inside (show x ∈ Ioo 0 k.b from ⟨a,b⟩)
  apply ContinuousAt.continuousWithinAt
  apply g.inverse_strict.continuousAt_of_image_mem_nhds (Icc_mem_nhds a b)
  rw [g.inverse_image]
  exact Icc_mem_nhds h.1 h.2

theorem ddistance (hx : x ∈ Ioo 0 k.b) :
    HasDerivAt k.distance (k.density (k.distance x))⁻¹ x := by
  have h := g.inside hx
  exact HasDerivAt.of_local_left_inverse
    (g.inverse_cont.continuousAt (Icc_mem_nhds hx.1 hx.2))
    (g.dvolume h) (g.positive_density h).ne'
    (Eventually.mono (Icc_mem_nhds hx.1 hx.2) (fun _ hy => (g.covers hy).2))

omit g
theorem Good.volume_cont {g : k.Geometry} (h : g.Good f) :
    ContinuousOn (f ∘ k.distance) (Icc 0 k.b) :=
  h.cont.comp g.inverse_cont (fun _ hx => (g.covers hx).1)

theorem Good.change {g : k.Geometry} (h : g.Good f) (hx : x ∈ Ioo 0 k.b) :
    HasDerivAt (f ∘ k.distance) (deriv f (k.distance x)/k.density (k.distance x)) x := by
  have di := (h.smooth.differentiableOn (by simp) _ (g.inside hx)).differentiableAt
    (isOpen_Ioo.mem_nhds (g.inside hx))
  rw [div_eq_mul_inv]
  exact di.hasDerivAt.comp x (g.ddistance hx)

#print axioms inverse_cont
#print axioms ddistance
#print axioms Good.change
end PC3461.Polar.Raw.Geometry
end
