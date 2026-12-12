import OrbitResult
import NormResult

/- The same rod units used in the topological description are the
turns of the physical primitive axes. The formula holds at both
ends, although individual angular coordinates cease to be unique. -/
open Set Filter Topology BiaxialHorizon
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace PC3461.Orbit
open LensTorus Global AdSGeometry

variable {H : Type*} [TopologicalSpace H] [AddAction Torus H]
  {P Q : Rod} {n : ℕ} [NeZero n] {q : (ZMod n)ˣ}
  {Λ a b : ℝ} {d : OrbitData} (p : Norm.Frame Λ a b d)

def original (V R x : ℝ) (z : ℝ × ℝ) :=
  shift (V,R,x,0,0) (Lens.basis (p.rod 1) (p.rod (-1)) z)

theorem normalized (V R x : ℝ) (z : ℝ × ℝ) :
    p.change (original p V R x z) = pack p.space V (p.c*R) (Norm.Frame.ψ a b x) z := by
  have e : p.change (V,R,x,0,0) = (V,p.c*R,Norm.Frame.ψ a b x,0,0) := by
    change (V,p.c*R,Norm.Frame.ψ a b x,p.c*0,p.δ*0) = _
    simp
  rw [original,p.turns,e,pack]
  have st : p.angles (Lens.basis (p.rod 1) (p.rod (-1)) z) = rods p.space z := by
    change p.angles (z.1 • p.rod 1+z.2 • p.rod (-1)) = _
    rw [map_add,map_smul,map_smul,Norm.Frame.rod,Norm.Frame.rod,
      LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
    rfl
  rw [st]

def spacetime (F : H ≃ₜ Horizon q) : (ℝ × ℝ × H) ≃ₜ Spacetime q where
  toFun z := (z.1,p.c*z.2.1,F z.2.2)
  invFun z := (z.1,z.2.1 / p.c,F.symm z.2.2)
  left_inv z := by simp [p.pc.ne']
  right_inv z := by simp [mul_div_cancel₀ _ p.pc.ne']
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem glued {h : Slice P Q H} {F : H ≃ₜ Horizon q} (g : Glued h q F)
    (V R : ℝ) (x : Segment) (z : ℝ × ℝ) :
    spacetime p F (V,R,turns P Q (LensLattice.reduce z) +ᵥ h.path x) =
      p.project q (original p V R (Norm.Frame.φ a b x.val) z) := by
  rw [Norm.Frame.project,normalized,p.left,projection_pack p.twisted]
  exact Prod.ext rfl (Prod.ext rfl (g.2 _ _ _ (g.1 x)))

variable [T2Space H] [ContinuousVAdd Torus H]

/-- The original physical data, the quotient of the abstract torus
section, and the normalized spacetime representatives agree in the
rod coordinates, with the full gluing across both axes. -/
theorem physical (h : Slice P Q H) (hl : Λ < 0) (reg : RegularSphericalData a b d)
    (vac : VacuumEquations Λ a b d) :
    ∃ (p : Norm.Frame Λ a b d) (n : ℕ) (_ : NeZero n) (q : (ZMod n)ˣ) (F : H ≃ₜ Horizon q),
      (det P Q).natAbs = n ∧ periods P Q = LensLattice.lattice q ∧ Glued h q F ∧
      Full p.space ∧ Twisted p.space ∧
      (∀ x, ξ x ∈ Ioo a b → ∀ y z, p.space.chart.g (p.change x)
        (D p.change x y) (D p.change x z) = -Λ*Norm.metric d p.c x y z) ∧
      ∀ V R (x : Segment) z,
        spacetime p F (V,R,turns P Q (LensLattice.reduce z) +ᵥ h.path x) =
          p.project q (original p V R (Norm.Frame.φ a b x.val) z) := by
  obtain ⟨p⟩ := Norm.exists_frame hl reg vac
  obtain ⟨n,nz,hq,q,⟨_,lat,F,g⟩,_⟩ := classify h
  exact ⟨p,n,nz,q,F,hq,lat,g,p.full,p.twisted,fun _ hx => p.pullback hx,glued p g⟩

#print axioms normalized
#print axioms glued
#print axioms physical
end PC3461.Orbit
end
