import DoroPilot.ClassifiedQ0
import DoroPilot.DoroNonsimple
import DoroPilot.OuterStructure

/-!
# Finite Doro from recognition of the ordinary simple group and its graph frame

Hall, Theorem 3.4 (Liebeck's Proposition and Theorem 4.1), gives the finite
simple group and its distinguished complement up to conjugacy. For the formulation
with a nontrivial action by automorphisms, see Grishkov–Zavarnitsine, Lagrange's
theorem, Lemma 4. Its proof also excludes inner rotation. The recognition hypothesis
below specifies only the projective group and its graph subgroup.
-/

namespace Doro

/-- Recognition in terms of the group and its unlabelled graph subgroup. The group
isomorphism absorbs conjugacy of the subgroup in the full automorphism group. -/
def LiebeckRecognition : Prop :=
  ∀ (B : Type) [Group B] [Finite B] [IsSimpleGroup B] (r s : MulAut B),
    ¬ IsMulCommutative B → AutomorphismTriality r s → (∃ x, r x ≠ x ∨ s x ≠ x) →
    ∃ (F : Type) (_ : Field F) (_ : Finite F) (e : D4.Projective F ≃* B),
      Subgroup.closure {(e.trans r).trans e.symm, (e.trans s).trans e.symm} =
        (D4.diagramHom F).range

/-- Once the graph subgroup is recognized, a diagram automorphism aligns the
particular rotation and reflection. This also fixes the ordering of the outer nodes. -/
theorem pinned_graph_of_recognition (h : LiebeckRecognition)
    (B : Type) [Group B] [Finite B] [IsSimpleGroup B] (r s : MulAut B)
    (hn : ¬ IsMulCommutative B) (T : AutomorphismTriality r s)
    (hm : ∃ x, r x ≠ x ∨ s x ≠ x) :
    ∃ (F : Type) (_ : Field F) (_ : Finite F) (e : D4.Projective F ≃* B),
      (∀ n o t, r (e (D4.projectivePin n o t)) = e (D4.projectivePin n.rotate o t)) ∧
      (∀ n o t, s (e (D4.projectivePin n o t)) = e (D4.projectivePin n.swap o t)) := by
  obtain ⟨F, _, _, e, hS⟩ := h B r s hn T hm
  let a := (e.trans r).trans e.symm
  let b := (e.trans s).trans e.symm
  have ea x : e (a x) = r (e x) := e.apply_symm_apply _
  have eb x : e (b x) = s (e x) := e.apply_symm_apply _
  have T' : AutomorphismTriality a b := T.transport e
  obtain ⟨d, _, hd, hd'⟩ := D4.align_graph_pair a b T' hS
  refine ⟨F, inferInstance, inferInstance, d.trans e, ?_, ?_⟩
  · intro n o t
    exact (ea _).symm.trans (congrArg e (hd n o t))
  · intro n o t
    exact (eb _).symm.trans (congrArg e (hd' n o t))

/-- The graph-to-Paige identification, transported across a pinned group isomorphism. -/
theorem paige_of_pinned_graph {B F : Type*} [Group B] [Field F]
    (r s : MulAut B) (e : D4.Projective F ≃* B)
    (hr : ∀ n o t, r (e (D4.projectivePin n o t)) = e (D4.projectivePin n.rotate o t))
    (hs : ∀ n o t, s (e (D4.projectivePin n o t)) = e (D4.projectivePin n.swap o t)) :
    ∃ f : Zorn.Paige F → B, Function.Injective f ∧ f 1 = 1 ∧
      Set.range f = Set.range (fun x : B => x⁻¹ * s x) ∧
      ∀ x y, f (x * y) = (r (f x))⁻¹ * f y * (r (r (f x)))⁻¹ := by
  let r₀ := (e.trans r).trans e.symm
  let s₀ := (e.trans s).trans e.symm
  have hr₀ n o t : r₀ (D4.projectivePin n o t) = D4.projectivePin n.rotate o t := by
    change e.symm (r (e _)) = _
    rw [hr, e.symm_apply_apply]
  have hs₀ n o t : s₀ (D4.projectivePin n o t) = D4.projectivePin n.swap o t := by
    change e.symm (s (e _)) = _
    rw [hs, e.symm_apply_apply]
  have er x : e (r₀ x) = r (e x) := e.apply_symm_apply _
  have es x : e (s₀ x) = s (e x) := e.apply_symm_apply _
  obtain ⟨_, u, u1, umul⟩ := D4.graphTranslation_equiv r₀ s₀ hr₀ hs₀
  refine ⟨fun x => e (u x).val, e.injective.comp (Subtype.val_injective.comp u.injective), ?_, ?_, ?_⟩
  · exact (congrArg e u1).trans e.map_one
  · ext y
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨g, hg⟩ := (u x).property
      refine ⟨e g, ?_⟩
      change (e g)⁻¹ * s (e g) = e (u x).val
      rw [← hg]
      exact (show e (g⁻¹ * s₀ g) = _ by rw [map_mul, map_inv, es]).symm
    · rintro ⟨g, rfl⟩
      let z : ↥(Set.range (fun a => a⁻¹ * s₀ a)) :=
        ⟨(e.symm g)⁻¹ * s₀ (e.symm g), e.symm g, rfl⟩
      refine ⟨u.symm z, ?_⟩
      change e (u (u.symm z)).val = g⁻¹ * s g
      rw [u.apply_symm_apply]
      change e ((e.symm g)⁻¹ * s₀ (e.symm g)) = _
      rw [map_mul, map_inv, es, e.apply_symm_apply]
  · intro x y
    simpa only [map_mul, map_inv, er] using congrArg e (umul x y)

/-- Doro's elementary nonsimple reduction and the graph-loop computation discharge the
two branches of the former classification input. -/
theorem simpleTrialityClassification_of_liebeck (h : LiebeckRecognition) :
    FiniteSimpleTrialityClassification := by
  intro B _ _ r s nonabelian triality moving simple
  rcases TrialityFactors.simple_or_coordinate triality simple nonabelian with ordinary | triple
  · right
    obtain ⟨F,_,_,e,hr,hs⟩ := pinned_graph_of_recognition h B r s nonabelian triality moving
    exact ⟨F,inferInstance,inferInstance,paige_of_pinned_graph r s e hr hs⟩
  · exact Or.inl triple

/-- The zero-3-core theorem from ordinary simple-group and graph-frame recognition. -/
theorem q0_of_liebeckRecognition (h : LiebeckRecognition) : Q0 :=
  q0_of_simpleTrialityClassification (simpleTrialityClassification_of_liebeck h)

/-- The finite Doro theorem from ordinary simple-group and graph-frame recognition. -/
theorem finiteDoro_of_liebeckRecognition (h : LiebeckRecognition) : FiniteDoro :=
  finiteDoro_of_Q0 (q0_of_liebeckRecognition h)

end Doro
