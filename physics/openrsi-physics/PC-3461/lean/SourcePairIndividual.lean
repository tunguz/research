import SourcePairMaps

/- All isometries of the entire original Gaussian null product.
The affine factor permits either sign of the nonzero time scale.
The horizon map is independent of both null coordinates. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1850000
noncomputable section
namespace PC3461.Original.Reduction
open PC3461.Field LensTorus Global
variable {H J : Type*} [TopologicalSpace H] [AddAction Torus H]
    [TopologicalSpace J] [AddAction Torus J]
    {A : MetricAtlas H} {A' : MetricAtlas J}
    {F : H → ℝ} {F' : J → ℝ} {Λ : ℝ}
    (α : Reduction A Λ F) (β : Reduction A' Λ F')

theorem receive_formula {Φ : Spacetime α.label ≃ₜ Spacetime β.label}
    {ψ : Horizon α.label ≃ₜ Horizon β.label} {c d : ℝ}
    (g : ∀ z, β.space.G (radialCoord β.label (ψ z))=α.space.G (radialCoord α.label z))
    (e : ∀ V R z, Φ (V,R,z)=(c*V+d,R/c,ψ z)) (V R : ℝ) (p : H) :
    α.receive β Φ (V,R,p) = (c*V+d,R/c,α.spatial β ψ p) := by
  have r : β.model.radius (ψ (α.model.φ p))=α.model.radius (α.model.φ p) :=
    congrArg (fun t => -Λ/t) (g _)
  change β.map.symm (Φ (V,R*α.model.radius (α.model.φ p),α.model.φ p)) = _
  rw [e]
  change (c*V+d,R*α.model.radius (α.model.φ p)/c/β.model.radius (ψ (α.model.φ p)),
    α.spatial β ψ p) = _
  rw [r,div_right_comm,mul_div_cancel_right₀ _ (α.model.radius_pos _).ne']

theorem send_formula {Φ : Body H ≃ₜ Body J} {φ : H ≃ₜ J} {c d : ℝ}
    (h : Pair.Preserves α.space β.space α.label β.label (α.conjugate β φ))
    (e : ∀ V R p, Φ (V,R,p)=(c*V+d,R/c,φ p)) (V R : ℝ) (z : Horizon α.label) :
    α.send β Φ (V,R,z) = (c*V+d,R/c,α.conjugate β φ z) := by
  have r : β.model.radius (α.conjugate β φ z)=α.model.radius z :=
    congrArg (fun t => -Λ/t) (α.factor β h z)
  change β.map (Φ (V,R/α.model.radius z,α.model.φ.symm z)) = _
  rw [e]
  change (c*V+d,R/α.model.radius z/c*β.model.radius (α.conjugate β φ z),α.conjugate β φ z) = _
  rw [r,div_right_comm,div_mul_cancel₀ _ (α.model.radius_pos _).ne']

variable [T2Space H] [ContinuousVAdd Torus H] [T2Space J] [ContinuousVAdd Torus J]

include α β in
theorem individual {Φ : Body H ≃ₜ Body J} :
    Preserves A F A' F' Φ ↔
      ∃ (c d : ℝ) (φ : H ≃ₜ J), c≠0 ∧ HorizonIso A A' φ ∧
        ∀ (V R : ℝ) (p : H), Φ (V,R,p)=(c*V+d,R/c,φ p) := by
  constructor
  · intro h
    obtain ⟨c,d,ψ,nc,b,g,e⟩ := separate_pair α.complete.1 β.complete.1 α.complete.2.1
      β.complete.2.1 (α.transport β h)
    exact ⟨c,d,α.spatial β ψ,nc,α.spatial_isometry β b,fun V R p => by
      simpa only [α.cancel β] using α.receive_formula β g e V R p⟩
  rintro ⟨c,d,φ,nc,h,e⟩
  have b := (α.horizon_maps β).mp h
  have k : Atlas.Preserves α.space β.space α.label β.label (product (α.conjugate β φ)) :=
    (Pair.product_iff α.complete.1 β.complete.1 α.complete.2.1 β.complete.2.1).mp b
  exact (α.maps β).mpr (change_base α.complete.1 β.complete.1 α.complete.2.1 β.complete.2.1 k
    (d:=d) nc (α.send_formula β b e))

#print axioms individual
end PC3461.Original.Reduction
end
