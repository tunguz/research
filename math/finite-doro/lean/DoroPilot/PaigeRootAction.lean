import DoroPilot.D4Transitivity
import DoroPilot.D4Action
import DoroPilot.GraphPaige

/-! # The projective root action on the Paige loop -/

namespace Doro.D4

open Zorn

variable {F : Type*} [Field F]

theorem elementary_transitive_on_unit (x : Vector F) (hx : form x = 1) :
    ∃ g : elementary F, g.val base = x := by
  apply transitive_on_unit x hx (fun y => ∃ g : elementary F, g.val base = y) ⟨1, rfl⟩
  rintro i j t v ⟨g,rfl⟩
  exact ⟨root i j t * g,rfl⟩

theorem restrictPaige_transitive (x : Paige F) : ∃ g : elementary F, restrictPaige F g 1 = x := by
  obtain ⟨a,rfl⟩ := project_surjective x
  have hn : form (coords a.val) = 1 := by
    rw [← norm_matrixOf, matrixOf_coords, a.property]
  obtain ⟨g,hg⟩ := elementary_transitive_on_unit (coords a.val) hn
  refine ⟨g, ?_⟩
  rw [← project_one, restrict_project]
  apply congrArg project
  apply Subtype.ext
  change matrixOf (g.val (coords oneMatrix)) = a.val
  have e : coords (oneMatrix : Zorn.Matrix F) = base := by
    funext i; fin_cases i <;> simp [coords,oneMatrix,base]
  rw [e,hg,matrixOf_coords]

/-- A simple projective quotient with the pinned generator relations in its three
octonion actions has the Paige loop as its graph-triality translations. -/
theorem paigeModel_of_rootAction {B : Type*} [Group B] [IsSimpleGroup B] (r s : MulAut B)
    (p : elementary F →* B) (hp : Function.Surjective p)
    (hsign : ∀ g, p g = 1 → (∀ v, g.val v = v) ∨ (∀ v, g.val v = -v))
    (T : Set (elementary F)) (hT : Subgroup.closure T = ⊤)
    (hpin : ∀ t ∈ T, ∃ (A : Autotopism (Paige F)) (tr ts : elementary F),
      thirdProj _ A = restrictPaige F t ∧ p tr = r (p t) ∧ p ts = s (p t) ∧
      thirdProj _ (autoRho _ A) = restrictPaige F tr ∧
      thirdProj _ (autoSigma _ A) = restrictPaige F ts) :
    ∃ f : Paige F → B, Function.Injective f ∧ f 1 = 1 ∧
      Set.range f = Set.range (fun x : B => x⁻¹ * s x) ∧
      ∀ x y, f (x * y) = (r (f x))⁻¹ * f y * (r (r (f x)))⁻¹ := by
  exact paigeModel_of_projectedGenerators r s p hp (restrictPaige F)
    (fun g hg => scalarSigns_fix _ (hsign g hg)) restrictPaige_transitive T hT hpin

end Doro.D4
