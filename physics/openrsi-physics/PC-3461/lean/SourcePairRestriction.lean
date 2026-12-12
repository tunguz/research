import SourcePairProduct

/- Restriction to the radius-one slice recovers the spatial quadratic
form, the mixed term, and the potential. Polarization recovers g. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
namespace PC3461.Original
open PC3461.Field LensTorus AdSGeometry
variable {H J : Type*} [TopologicalSpace H] [AddAction Torus H]
    [TopologicalSpace J] [AddAction Torus J]
    {A : MetricAtlas H} {A' : MetricAtlas J} {φ : H ≃ₜ J}
    {F : H → ℝ} {F' : J → ℝ} {Λ : ℝ}

theorem restrict_product (h : Preserves A F A' F' (product φ)) : HorizonIso A A' φ := by
  intro p q x hx f cf hf e
  let i (z : Action.T) := flatten (0,1,z)
  obtain ⟨s,m⟩ := h p q (i x) hx (extend f) (extend_cont cf) hf (extended e)
  have t : ContDiffAt ℝ ∞ i x :=
    flatten.contDiff.contDiffAt.comp (f:=fun z => ((0:ℝ),(1:ℝ),z)) x (by fun_prop)
  have j : ContDiffAt ℝ ∞ f x :=
    rest.contDiff.contDiffAt.comp (f:=extend f ∘ i) x (s.comp x t)
  have r (u : Action.T) (a : ℝ) :
      2*a*0 + A.g p x u u + 2*1*a*A.h p x u + 1^2*a^2*F (A.coord p x) =
      2*a*0 + A'.g q (f x) (fderiv ℝ f x u) (fderiv ℝ f x u) +
      2*1*a*A'.h q (f x) (fderiv ℝ f x u) + 1^2*a^2*F' (A'.coord q (f x)) := by
    have g := m (flatten (a,0,u))
    rw [AdSGeometry.D,extend_deriv (x:=i x) j] at g
    exact g
  have d (u : Action.T) : A.g p x u u=A'.g q (f x) (fderiv ℝ f x u) (fderiv ℝ f x u) := by
    simpa using r u 0
  refine ⟨j,?_,fun u => ?_⟩
  · intro u z
    have k := d (u+z)
    simp only [map_add,add_apply,A.sym p x hx z u,
      A'.sym q (f x) hf (fderiv ℝ f x z) (fderiv ℝ f x u)] at k
    linarith [d u,d z]
  linarith [r u 1,r u (-1)]

theorem horizon_iff (eq : Intrinsic.Vacuum A Λ F) (eq' : Intrinsic.Vacuum A' Λ F') :
    HorizonIso A A' φ ↔ Preserves A F A' F' (product φ) :=
  ⟨fun h => h.product_isometry eq eq',restrict_product⟩

#print axioms restrict_product
#print axioms horizon_iff
end PC3461.Original
end
