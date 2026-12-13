import DoroPilot.IntrinsicPaige
import DoroPilot.D4ProjectivePin
import DoroPilot.D4RootTriples

/-!
# The Paige translation loop of the split D₄ graph automorphisms

The group is the elementary split orthogonal vector group modulo scalar signs. Its
diagram automorphisms are specified by the pinned root elements. The result holds over
every field, including characteristic two.
-/

namespace Doro.D4

/-- Doro's graph-triality identification in the pinned projective matrix model. -/
theorem graphTriality_paige (F : Type*) [Field F] :
    ∃ r s : MulAut (Projective F),
      (∀ n o t, r (projectivePin n o t) = projectivePin n.rotate o t) ∧
      (∀ n o t, s (projectivePin n o t) = projectivePin n.swap o t) ∧
      AutomorphismTriality r s ∧
      ∃ f : Zorn.Paige F → Projective F, Function.Injective f ∧ f 1 = 1 ∧
        Set.range f = Set.range (fun x : Projective F => x⁻¹ * s x) ∧
        ∀ x y, f (x * y) = (r (f x))⁻¹ * f y * (r (r (f x)))⁻¹ := by
  let gen (i : Node × Bool × F) := pinRoot i.1 i.2.1 i.2.2
  have hrange : Set.range gen = {g : elementary F | ∃ n o t, g = pinRoot n o t} := by
    ext g
    constructor
    · rintro ⟨⟨n,o,t⟩,rfl⟩; exact ⟨n,o,t,rfl⟩
    · rintro ⟨n,o,t,rfl⟩; exact ⟨⟨n,o,t⟩,rfl⟩
  let p := QuotientGroup.mk' (scalarSubgroup F)
  have hker : p.ker = (restrictPaige F).ker :=
    (QuotientGroup.ker_mk' _).trans (ker_restrictPaige F).symm
  obtain ⟨r,s,hr,hs,htri,hf⟩ := realize_paige_graph_frame p
    (QuotientGroup.mk'_surjective _) (restrictPaige F) hker restrictPaige_transitive gen
    (fun i => pinRoot i.1.rotate i.2.1 i.2.2) (fun i => pinRoot i.1.swap i.2.1 i.2.2)
    (hrange ▸ closure_pinRoots F) (fun i => pinTriple i.1 i.2.1 i.2.2)
    (fun i => third_pinTriple i.1 i.2.1 i.2.2)
    (fun i => third_pinTriple_rotate i.1 i.2.1 i.2.2)
    (fun i => third_pinTriple_swap i.1 i.2.1 i.2.2)
  exact ⟨r,s,fun n o t => hr ⟨n,o,t⟩,fun n o t => hs ⟨n,o,t⟩,htri,hf⟩

/-- The values on the eight pinned simple root families determine a projective
group automorphism. -/
theorem projectiveAut_ext {F : Type*} [Field F] {a b : MulAut (Projective F)}
    (h : ∀ n o t, a (projectivePin n o t) = b (projectivePin n o t)) : a = b := by
  let p := QuotientGroup.mk' (scalarSubgroup F)
  have e : a.toMonoidHom.comp p = b.toMonoidHom.comp p :=
    MonoidHom.eq_of_eqOn_dense (closure_pinRoots F) (by
      rintro g ⟨n,o,t,rfl⟩
      exact h n o t)
  apply MulEquiv.ext
  intro x
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (scalarSubgroup F) x
  exact DFunLike.congr_fun e g

/-- The bijection onto the literal subtype of graph translations, with the
triality product and the identity verified for any pair realizing the pinning. -/
theorem graphTranslation_equiv {F : Type*} [Field F] (r s : MulAut (Projective F))
    (hr : ∀ n o t, r (projectivePin n o t) = projectivePin n.rotate o t)
    (hs : ∀ n o t, s (projectivePin n o t) = projectivePin n.swap o t) :
    AutomorphismTriality r s ∧
      ∃ e : Zorn.Paige F ≃ ↥(Set.range (fun g : Projective F => g⁻¹ * s g)),
        (e 1).val = 1 ∧
        ∀ x y, (e (x*y)).val = (r (e x).val)⁻¹ * (e y).val * (r (r (e x).val))⁻¹ := by
  obtain ⟨r',s',hr',hs',htri,f,hinj,h1,hrange,hmul⟩ := graphTriality_paige F
  have er : r' = r := projectiveAut_ext (fun n o t => (hr' n o t).trans (hr n o t).symm)
  have es : s' = s := projectiveAut_ext (fun n o t => (hs' n o t).trans (hs n o t).symm)
  subst r'; subst s'
  let e := (Equiv.ofInjective f hinj).trans (Equiv.subtypeEquivRight (fun _ => Set.ext_iff.mp hrange _))
  exact ⟨htri,e,h1,hmul⟩

end Doro.D4
