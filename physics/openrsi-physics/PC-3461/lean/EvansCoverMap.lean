import EvansCutoffPeriods

/-! The angular covering is an open quotient, also in a family with a
real parameter. This permits descent of jointly continuous derivatives
from the two real angular coordinates to the Hopf torus. -/
open Topology
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace PC3461.Evans.Geometry

def cover (x : ℝ × ℝ) : Angles := hopf x.1 + azimuth x.2

private def phases : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun x := ((x.1+x.2/2)/(2*Real.pi),(x.1-x.2/2)/(2*Real.pi))
  invFun y := ((y.1+y.2)*Real.pi,(y.1-y.2)*(2*Real.pi))
  left_inv := by
    intro x
    ext <;> dsimp <;> field_simp <;> ring
  right_inv := by
    intro y
    ext <;> dsimp <;> field_simp <;> ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private def phase : ℝ → AddCircle (1:ℝ) := fun t => ↑t

private theorem cover_eq : cover = (Prod.map phase phase) ∘ phases :=
  funext fun x => hopf_angles x.1 x.2

theorem cover_add (x y : ℝ × ℝ) : cover (x+y) = cover x + cover y := by
  simp only [cover,hopf_angles,Prod.fst_add,Prod.snd_add]
  apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,← AddCircle.coe_add] <;>
    congr 1 <;> ring

theorem cover_surjective : Function.Surjective cover := by
  intro a
  obtain ⟨ψ,φ,h⟩ := hopf_surjective a
  exact ⟨(ψ,φ),h⟩

theorem cover_open : IsOpenMap cover := by
  have h : IsOpenMap phase := QuotientAddGroup.isOpenMap_coe
  rw [cover_eq]
  exact (h.prodMap h).comp phases.isOpenMap

theorem cover_continuous : Continuous cover := by
  have h : Continuous phase := QuotientAddGroup.continuous_mk
  rw [cover_eq]
  exact (h.prodMap h).comp phases.continuous

theorem cover_quotient : IsQuotientMap cover :=
  cover_open.isQuotientMap cover_continuous cover_surjective

theorem cover_product_open : IsOpenMap (fun p : ℝ × (ℝ × ℝ) => (p.1,cover p.2)) := by
  have h : IsOpenMap (id : ℝ → ℝ) := (Homeomorph.refl ℝ).isOpenMap
  exact h.prodMap cover_open

theorem cover_product : IsQuotientMap (fun p : ℝ × (ℝ × ℝ) => (p.1,cover p.2)) :=
  cover_product_open.isQuotientMap (continuous_id.prodMap cover_continuous)
    (Function.surjective_id.prodMap cover_surjective)

#print axioms cover_add
#print axioms cover_quotient
#print axioms cover_product_open
#print axioms cover_product
end PC3461.Evans.Geometry
