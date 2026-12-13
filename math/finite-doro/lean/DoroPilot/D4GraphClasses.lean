import DoroPilot.D4Witt
import DoroPilot.D4OddForms
import DoroPilot.D4RankOdd
import DoroPilot.D4RecognitionWitness

/-! # The two inner classes in the pinned graph coset -/

namespace Doro.D4

/-- The ordinary orthogonal-group involution statement required for recognition. -/
theorem orthogonalRankTable (F : Type*) [Field F] [Finite F] : OrthogonalRankTable F :=
  orthogonalRankTable_of_oddForms (oddFormClassification F)

/-- The bound on inner classes in the pinned graph coset is unconditional
over all finite fields, including the field of two elements. -/
theorem graph_classes (F : Type*) [Field F] [Finite F] :
    AtMostTwoClasses (graphReflection F) :=
  atMostTwo_of_orthogonal signedSwap_square_ne_neg
    (orthogonalClasses_of_rank (orthogonalGeneration F) (orthogonalRankTable F) coset_rank_odd)

/-- The pinned graph reflection and an explicit twist give distinct inner
classes and exhaust all involutions of their inner coset. -/
theorem graph_classes_exactly_two (F : Type*) [Field F] [Finite F] :
    ∃ b : MulAut (Projective F), (∃ u, b = MulAut.conj u * graphReflection F) ∧
      b*b = 1 ∧ ¬ InnerConjugate (graphReflection F) b ∧
      ∀ a : MulAut (Projective F), (∃ u, a = MulAut.conj u * graphReflection F) →
        a*a = 1 → InnerConjugate a (graphReflection F) ∨ InnerConjugate a b := by
  obtain ⟨b,hb,hb2,x,hx,hne⟩ := twisted_graph_involution F
  have T : AutomorphismTriality (graphRotation F) (graphReflection F) :=
    (graphTriality_paige F).choose_spec.choose_spec.2.2.1
  have distinct : ¬ InnerConjugate (graphReflection F) b :=
    fun h => hne (class_cube T ⟨1,by simp⟩ h x hx)
  refine ⟨b,hb,hb2,distinct,?_⟩
  intro a ha ha2
  exact (graph_classes F a (graphReflection F) b ha ⟨1,by simp⟩ hb
    ha2 (MulEquiv.ext T.square) hb2).imp_right (fun h => h.resolve_right distinct)

end Doro.D4
