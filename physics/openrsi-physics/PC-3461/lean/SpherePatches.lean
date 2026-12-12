import SphereUnion
import GlobalSphere

/- The ordinary unit sphere in ℂ² is simply connected. Each stereographic
chart is contractible and their overlap is punctured three-space. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace PC3461.Spherical

open Global Metric
abbrev C2 := EuclideanSpace ℂ (Fin 2)
abbrev R3 := EuclideanSpace ℝ (Fin 3)
abbrev Round := ↥(Metric.sphere (0 : C2) 1)

local instance dim : Fact (Module.finrank ℝ C2 = 3+1) := by
  constructor
  rw [← Module.finrank_mul_finrank ℝ ℂ C2]
  simp [C2,Complex.finrank_real_complex]

def patch (p : Round) : ↥({p}ᶜ : Set Round) ≃ₜ R3 :=
  ((Homeomorph.setCongr (stereographic'_source (n:=3) p).symm).trans
    (stereographic' 3 p).toHomeomorphSourceTarget).trans
    ((Homeomorph.setCongr (stereographic'_target (n:=3) p)).trans (Homeomorph.Set.univ _))

theorem patch_simple (p : Round) : IsSimplyConnected ({p}ᶜ : Set Round) :=
  (patch p).toHomotopyEquiv.simplyConnectedSpace

theorem punctured {p q : Round} (ne : q ≠ p) :
    IsPathConnected (({p}ᶜ ∩ {q}ᶜ) : Set Round) := by
  let A := patch p
  let y : ↥({p}ᶜ : Set Round) := ⟨q,ne⟩
  have hr : 1 < Module.rank ℝ R3 := by
    rw [← Module.finrank_eq_rank]
    norm_num [R3]
  have hp := (isPathConnected_compl_singleton_of_one_lt_rank hr (A y)).image
    (continuous_subtype_val.comp A.symm.continuous)
  have eq : (Subtype.val ∘ A.symm) '' ({A y}ᶜ : Set R3) =
      (({p}ᶜ ∩ {q}ᶜ) : Set Round) := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      refine ⟨(A.symm x).property,?_⟩
      intro he
      have t : A.symm x = y := Subtype.ext he
      exact hx (A.symm_apply_eq.mp t)
    rintro ⟨h,k⟩
    let u : ↥({p}ᶜ : Set Round) := ⟨z,h⟩
    exact ⟨A u,fun e => k (congrArg Subtype.val (A.injective e)),
      congrArg Subtype.val (A.symm_apply_apply u)⟩
  exact eq ▸ hp

theorem round_simple (p q : Round) (ne : q ≠ p) : SimplyConnectedSpace Round := by
  apply two_patches isClosed_singleton.isOpen_compl isClosed_singleton.isOpen_compl
    (patch_simple p) (patch_simple q) (punctured ne)
  intro y
  by_cases e : y=p
  · exact Or.inr (show y ≠ q from e ▸ ne.symm)
  exact Or.inl e

#print axioms patch_simple
#print axioms punctured
#print axioms round_simple
end PC3461.Spherical
end
