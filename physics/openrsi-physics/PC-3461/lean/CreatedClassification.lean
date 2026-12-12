import CreatedPresentation

/- Original and constructed presentations share one criterion for
equivalence of the horizon tensors and of the entire spacetime.
The result also identifies individual maps by conjugation. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace PC3461.Created.Presentation
open Original LensTorus Global PC3461.Field
variable {H J : Type*} [TopologicalSpace H] [AddAction Torus H]
    [TopologicalSpace J] [AddAction Torus J]
    {A : MetricAtlas H} {A' : MetricAtlas J}
    {F : H → ℝ} {F' : J → ℝ} {Λ : ℝ}
    {M N : Space} {m n : ℕ} [NeZero m] [NeZero n]
    {q : (ZMod m)ˣ} {w : (ZMod n)ˣ}
    (u : Presentation A F Λ M q) (v : Presentation A' F' Λ N w)

include u v in
theorem factor {ψ : Horizon q ≃ₜ Horizon w} (h : Pair.Preserves M N q w ψ)
    (z : Horizon q) : radius Λ N w (ψ z)=radius Λ M q z := by
  have k : Atlas.Preserves M N q w (product ψ) :=
    (Pair.product_iff u.full v.full u.twisted v.twisted).mp h
  obtain ⟨_,_,_,e⟩ := separated u.full v.full u.twisted v.twisted k
  exact congrArg (fun x => -Λ/x) (e 0 0 z).2

theorem spatial_isometry {ψ : Horizon q ≃ₜ Horizon w}
    (h : Pair.Preserves M N q w ψ) : HorizonIso A A' (u.spatial v ψ) := by
  have k : Atlas.Preserves M N q w (product ψ) :=
    (Pair.product_iff u.full v.full u.twisted v.twisted).mp h
  have e : u.receive v (product ψ) = product (u.spatial v ψ) := by
    ext x : 1
    change (x.1,x.2.1*radius Λ M q (u.horizon x.2.2)/radius Λ N w (ψ (u.horizon x.2.2)),
      u.spatial v ψ x.2.2) = (x.1,x.2.1,u.spatial v ψ x.2.2)
    rw [u.factor v h,mul_div_cancel_right₀ _ (pos u.negative M q _).ne']
  have b := u.restore v k
  rw [e] at b
  exact restrict_product b

theorem horizon_maps (eq : Intrinsic.Vacuum A Λ F) (eq' : Intrinsic.Vacuum A' Λ F')
    {φ : H ≃ₜ J} : HorizonIso A A' φ ↔ Pair.Preserves M N q w (u.conjugate v φ) := by
  constructor
  · intro h
    have k := u.transport v (h.product_isometry eq eq')
    apply (Pair.product_iff u.full v.full u.twisted v.twisted).mpr
    apply change_base u.full v.full u.twisted v.twisted k (d:=0) one_ne_zero
    intro V R z
    rw [one_mul,add_zero,div_one]
    rfl
  intro h
  have e : u.spatial v (u.conjugate v φ)=φ := by
    ext x : 1
    simp [spatial,conjugate]
  simpa only [e] using u.spatial_isometry v h

include u v in
theorem horizon_classification (eq : Intrinsic.Vacuum A Λ F) (eq' : Intrinsic.Vacuum A' Λ F') :
    (∃ φ, HorizonIso A A' φ) ↔ Resolution.Matches M N q w := by
  have t := Pair.classification q w u.full v.full u.twisted v.twisted
  constructor
  · rintro ⟨φ,h⟩
    exact t.mp ⟨_,(u.horizon_maps v eq eq').mp h⟩
  intro h
  obtain ⟨φ,e⟩ := t.mpr h
  exact ⟨_,u.spatial_isometry v e⟩

#print axioms spatial_isometry
#print axioms horizon_maps
#print axioms horizon_classification
end PC3461.Created.Presentation
end
