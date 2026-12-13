import DoroPilot.D4RecognitionClasses
import DoroPilot.D4RecognitionField
import DoroPilot.D4RecognitionWitness
import DoroPilot.D4Factorization

/-! # Conjugacy of the triality complement in the split D₄ case -/

namespace Doro.D4

variable {F : Type*} [Field F] {Φ : Subgroup (MulAut (Projective F))}

/-- After normalizing the outer images, ordinary involution data identify
the triality pair. This does not require classification of order-three
automorphisms, centralizer orders or conjugacy of triality complements. -/
theorem graph_pair_conjugate (data : GraphClassData F Φ) (r s : MulAut (Projective F))
    (T : AutomorphismTriality r s) (hr : ∃ g, r = MulAut.conj g * graphRotation F)
    (hs : ∃ g, ∃ f ∈ Φ, s = MulAut.conj g * graphReflection F * f) :
    ∃ d : MulAut (Projective F), (d.trans r).trans d.symm = graphRotation F ∧
      (d.trans s).trans d.symm = graphReflection F := by
  have A : AutomorphismTriality (graphRotation F) (graphReflection F) :=
    (graphTriality_paige F).choose_spec.choose_spec.2.2.1
  obtain ⟨g,f,hf,hs'⟩ := hs
  by_cases h : f = 1
  · rw [h, mul_one] at hs'
    apply align_standard_reflection A T (graph_fixed_factorization F) hr
    obtain ⟨b,hb,hb2,x,hx,hne⟩ := twisted_graph_involution F
    rcases data.two s (graphReflection F) b ⟨g,hs'⟩ ⟨1, by simp⟩ hb
        (MulEquiv.ext T.square) (MulEquiv.ext A.square) hb2 with e | e | e
    · exact e
    · exact (hne (class_cube T hr e x hx)).elim
    · exact (hne (class_cube A ⟨1,by simp⟩ e x hx)).elim
  · obtain ⟨t,u,htu,hpin⟩ := data.field_pin f hf h
    obtain ⟨x,hx,hne⟩ := field_twist_witness f t u htu hpin
    have e := data.field_class f hf h s ⟨g,hs'⟩ (MulEquiv.ext T.square)
    exact (hne (class_cube T hr e x hx)).elim

end Doro.D4
