import BridgeBasis

/- Eliminate the mixed equation and put the nonzero generator first. -/
open Set Matrix Filter Topology BiaxialHorizon
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
namespace PC3461.Section
open Polar PositiveReduction

variable {a b Λ x : ℝ} {d : OrbitData} {β : ℝ → Vec}
local notation "J" => Ioo a b
local notation "I" => Icc a b

theorem Equations.pick (e : Equations Λ a b d β) (nz : ¬ ∀ x ∈ J, β x = 0) :
    ∃ M : Mat, M.det=1 ∧ (∀ x ∈ J, generator d β x = M.col 0) ∧
      (∀ x ∈ I, (change M d).hAngular x = Mᵀ *ᵥ β x) ∧
      RegularSphericalData a b (change M d) ∧ VacuumEquations Λ a b (change M d) := by
  obtain ⟨w,hc,hf⟩ := e.integrate
  have hw : w ≠ 0 := by
    intro he
    apply nz
    intro y hy
    have q := (hf y (Ioo_subset_Icc_self hy)).symm
    rw [he,mulVec_zero] at q
    exact (smul_eq_zero.mp q).resolve_left (e.regular.gamma_positive y (Ioo_subset_Icc_self hy)).ne'
  obtain ⟨M,hm,h⟩ := rotate hw
  have fo (y : ℝ) (hy : y ∈ I) :=
    form_transform M e.regular h hy (hf y hy)
  refine ⟨M,hm,fun y hy => (hc y hy).trans (funext h).symm,fo,
    Polar.regular hm e.regular,?_,?_⟩
  · intro y hy
    rw [radial_transform hm e.regular hy,determinant hm]
    exact e.radial y hy
  · intro y hy i j
    change Section.angular (change M d) y i j = _
    rw [angular_transform hm e.regular hy,fo y (Ioo_subset_Icc_self hy),determinant hm,
      first_transform M e.regular hy,Polar.gram]
    change _ = _ - _ * d.hRadial y * _ / 2 + _
    simp only [Matrix.mul_apply,Matrix.mulVec_apply_eq_sum,Fin.sum_univ_two]
    simp only [Section.angular,e.angular y hy,Matrix.transpose_apply]
    ring

#print axioms Equations.pick
end PC3461.Section
end

noncomputable section
namespace PC3461.Distance
open Polar PositiveReduction Section

variable {Λ x t : ℝ} {d : OrbitData} {β : ℝ → Vec} {k : Raw}

theorem Equation.pick (e : Equation Λ k) (g : k.Geometry) (nz : ¬ ∀ x ∈ Ioo 0 k.b, Raw.Geometry.beta k x = 0) :
    ∃ M : Mat, M.det=1 ∧
      (∀ x ∈ Ioo 0 k.b, generator g.data (Raw.Geometry.beta k) x = M.col 0) ∧
      (∀ x ∈ Icc 0 k.b, (change M g.data).hAngular x = Mᵀ *ᵥ Raw.Geometry.beta k x) ∧
      RegularAxis 0 k.b 0 (change M g.data) (M⁻¹ *ᵥ g.left.u) ∧
      RegularAxis 0 k.b k.b (change M g.data) (M⁻¹ *ᵥ g.right.u) ∧
      RegularSphericalData 0 k.b (change M g.data) ∧
      VacuumEquations Λ 0 k.b (change M g.data) := by
  obtain ⟨A,h,gen,ang,reg,vac⟩ :=
    (((chart g).reduction e).reduction g.regular g.smooth_beta).pick nz
  exact ⟨A,h,gen,ang,axis h g.regular.determinant_zero.1 g.axis_left,
    axis h g.regular.determinant_zero.2 g.axis_right,reg,vac⟩

#print axioms Equation.pick
end PC3461.Distance
end

noncomputable section
namespace PC3461.Bridge
open PC3461.Field LensTorus Polar Walk Orbit Global AdSGeometry
variable {H : Type*} [TopologicalSpace H] [AddAction Torus H]
    {a : Data H} {d : Line.Model H} {k : Track a d}
    {A : MetricAtlas H} {Λ : ℝ} {F : H → ℝ}

variable [ContinuousVAdd Torus H] [T2Space H]
    {W : Type*} [TopologicalSpace W] [CompactSpace W]
    [SimplyConnectedSpace W] [LocallyPathConnectedSpace W] {π : W → H}

theorem rotating_gauge (h : Distance.Equation Λ k.raw)
    (nz : ¬ ∀ x ∈ Ioo 0 k.raw.b, Raw.Geometry.beta k.raw x = 0) (cov : IsCoveringMap π)
    (surj : Function.Surjective π) : Nonempty (Gauge k Λ) := by
  obtain ⟨P,Q,i,w,v,l,r,_,lp,rq⟩ := k.full_boundary cov surj
  obtain ⟨M,hm,c,u,le,ri,reg,vac⟩ := h.pick i.geometry nz
  change RegularAxis _ _ _ _ (M⁻¹ *ᵥ i.left.u) at le
  change RegularAxis _ _ _ _ (M⁻¹ *ᵥ i.right.u) at ri
  rw [w] at le
  rw [v] at ri
  exact ⟨⟨i,M,hm,c,u,P,Q,lp,rq,l,r,reg,vac,le,ri⟩⟩

#print axioms rotating_gauge
end PC3461.Bridge
end
