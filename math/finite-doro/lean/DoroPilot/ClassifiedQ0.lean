import DoroPilot.ZeroCore
import DoroPilot.SimpleTrialityClassification
import DoroPilot.ComponentCommutation
import DoroPilot.Containment

/-!
# Theorem 3.4 and finite Doro from the moving simple-triality models

The external classification input mentions only finite groups, a triality action and its
translation models. It contains no representation, marked vector, prime core or Doro
assertion. The component and zero-core arguments below connect it to the manuscript.
-/

namespace Doro

/-- The faithful zero-core theorem from the structural alternatives for the components. -/
theorem faithfulQ0_of_component_orbits
    (orbits : ∀ (A : Type) [Group A] [Finite A] (F : S3Frame A) (G : Subgroup A),
      IsTriality F G → ∀ H : Subgroup G, IsComponentOf H →
      ComponentOrbitAlternative F G (H.map G.subtype)) : FaithfulQ0 := by
  intro A V _ _ _ _ R F G hG hGS h3 ha v _ hρ hσ hcyc hf hcore
  apply zeroCore_of_components R F G hG hGS h3 ha hρ hσ hcyc hf hcore
  have h := components_act_trivially R F G hG hGS h3 ha hρ hσ hcyc (orbits A F G hG)
  exact fun H hs hp hsimple => h H ⟨hs,hp,hsimple⟩

/-- **Theorem 3.4** from the moving nonabelian part of the finite S-simple triality
classification, expressed solely as translation models of the central quotient. -/
theorem q0_of_movingTrialityModels (models : OrbitQuotient.MovingTrialityModels) : Q0 := by
  apply q0_of_faithfulQ0
  apply faithfulQ0_of_component_orbits
  intro A _ _ F G hG H hH
  let C := H.map G.subtype
  let K := orbitProduct F C
  have hc : C ≤ G := by rintro _ ⟨x, _, rfl⟩; exact x.property
  have : Group.IsPerfect H := hH.2.1
  have : Group.IsPerfect C := Group.IsPerfect.map _
  have : Group.IsPerfect K := isPerfect_orbitProduct F C
  apply OrbitQuotient.componentAlternative_of_models models F G C K (le_orbitProduct F C)
    (orbitProduct_le hG hc) (triality_orbitProduct hG hc)
  exact simpleModuloCenter_componentOrbit F hG hH

/-- The entire finite Doro theorem from the specified classification input. -/
theorem finiteDoro_of_movingTrialityModels (models : OrbitQuotient.MovingTrialityModels) :
    FiniteDoro := finiteDoro_of_Q0 (q0_of_movingTrialityModels models)

/-- Theorem 3.4 from the coordinate group with its frame or the graph case's Paige model. -/
theorem q0_of_movingOrbitClassification (h : OrbitQuotient.MovingOrbitClassification) : Q0 :=
  q0_of_movingTrialityModels (OrbitQuotient.movingTrialityModels_of_classification h)

/-- The finite Doro assertion, with the published classification cases as the sole premise. -/
theorem finiteDoro_of_movingOrbitClassification (h : OrbitQuotient.MovingOrbitClassification) :
    FiniteDoro := finiteDoro_of_Q0 (q0_of_movingOrbitClassification h)

/-- Theorem 3.4 from the finite simple-triality classification stated on automorphisms
of the abstract finite group. -/
theorem q0_of_simpleTrialityClassification (classification : FiniteSimpleTrialityClassification) :
    Q0 := q0_of_movingOrbitClassification
      (OrbitQuotient.movingOrbitClassification_of_simpleTriality classification)

/-- The finite Doro theorem from the external classification in its standalone form. -/
theorem finiteDoro_of_simpleTrialityClassification
    (classification : FiniteSimpleTrialityClassification) : FiniteDoro :=
  finiteDoro_of_Q0 (q0_of_simpleTrialityClassification classification)

end Doro
