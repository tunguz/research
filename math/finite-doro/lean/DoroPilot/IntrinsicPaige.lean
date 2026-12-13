import DoroPilot.PaigeRootAction
import DoroPilot.SimpleTrialityClassification

/-! # Constructing the pinned diagram action from its root autotopisms -/

namespace Doro

private noncomputable def liftImageAut {B D : Type*} [Group B] [Group D] (π : B →* D)
    (hπ : Function.Injective π) (a : MulAut D) (hf : ∀ x, a (π x) ∈ π.range)
    (hi : ∀ x, a.symm (π x) ∈ π.range) : MulAut B where
  toFun x := (MonoidHom.ofInjective hπ).symm ⟨a (π x),hf x⟩
  invFun x := (MonoidHom.ofInjective hπ).symm ⟨a.symm (π x),hi x⟩
  left_inv x := by
    apply hπ
    simp only [MonoidHom.apply_ofInjective_symm, MulEquiv.symm_apply_apply]
  right_inv x := by
    apply hπ
    simp only [MonoidHom.apply_ofInjective_symm, MulEquiv.apply_symm_apply]
  map_mul' x y := by
    apply hπ
    simp only [MonoidHom.apply_ofInjective_symm, map_mul]

private theorem liftImageAut_apply {B D : Type*} [Group B] [Group D] (π : B →* D)
    (hπ : Function.Injective π) (a : MulAut D) (hf hi) (x : B) :
    π (liftImageAut π hπ a hf hi x) = a (π x) :=
  MonoidHom.apply_ofInjective_symm hπ _

/-- A faithful projective root action and a generating pinning construct the diagram
automorphisms themselves. The triality laws and the exact translation-loop product
then follow inside the autotopism group. -/
theorem realize_paige_graph_frame {F E B I : Type*} [Field F] [Group E] [Group B]
    (p : E →* B) (hp : Function.Surjective p) (φ : E →* Equiv.Perm (Zorn.Paige F))
    (hker : p.ker = φ.ker) (htrans : ∀ x : Zorn.Paige F, ∃ g : E, φ g 1 = x)
    (gen rot refl : I → E) (hgen : Subgroup.closure (Set.range gen) = ⊤)
    (A : I → Autotopism (Zorn.Paige F))
    (hA : ∀ i, thirdProj _ (A i) = φ (gen i))
    (hR : ∀ i, thirdProj _ (autoRho _ (A i)) = φ (rot i))
    (hS : ∀ i, thirdProj _ (autoSigma _ (A i)) = φ (refl i)) :
    ∃ r s : MulAut B, (∀ i, r (p (gen i)) = p (rot i)) ∧
      (∀ i, s (p (gen i)) = p (refl i)) ∧ AutomorphismTriality r s ∧
      ∃ f : Zorn.Paige F → B, Function.Injective f ∧ f 1 = 1 ∧
        Set.range f = Set.range (fun x : B => x⁻¹ * s x) ∧
        ∀ x y, f (x * y) = (r (f x))⁻¹ * f y * (r (r (f x)))⁻¹ := by
  let L := Zorn.Paige F
  have hthird := thirdProj_injective (Zorn.paige_nucleus_eq_one F)
  obtain ⟨π,hπp⟩ := exists_autotopism_lift_of_generators hthird p hp φ hker.le
    (Set.range gen) hgen (by rintro _ ⟨i,rfl⟩; exact ⟨A i,hA i⟩)
  have hinj : Function.Injective π := by
    apply (MonoidHom.ker_eq_bot_iff π).mp
    apply le_bot_iff.mp
    rintro b hb
    obtain ⟨g,rfl⟩ := hp b
    have hg : g ∈ φ.ker := (hπp g).symm.trans (by
      rw [show π (p g) = 1 from hb, (thirdProj L).map_one])
    exact show g ∈ p.ker from hker ▸ hg
  have hg (i : I) : π (p (gen i)) = A i := hthird ((hπp _).trans (hA i).symm)
  have hr (i : I) : autoRho L (π (p (gen i))) = π (p (rot i)) :=
    hthird (by rw [hg,hR,hπp])
  have hs (i : I) : autoSigma L (π (p (gen i))) = π (p (refl i)) :=
    hthird (by rw [hg,hS,hπp])
  have stable (a : MulAut (Autotopism L)) (h : ∀ i, a (π (p (gen i))) ∈ π.range)
      (b : B) : a (π b) ∈ π.range := by
    obtain ⟨g,rfl⟩ := hp b
    have H : (⊤ : Subgroup E) ≤ π.range.comap (a.toMonoidHom.comp (π.comp p)) := by
      rw [← hgen, Subgroup.closure_le]
      rintro _ ⟨i,rfl⟩
      exact h i
    exact H (Subgroup.mem_top g)
  have hrf := stable (autoRho L) (fun i => ⟨_,(hr i).symm⟩)
  have hsf := stable (autoSigma L) (fun i => ⟨_,(hs i).symm⟩)
  have cube (x : Autotopism L) : autoRho L (autoRho L (autoRho L x)) = x :=
    DFunLike.congr_fun (autoRho_cube (L := L)) x
  have square (x : Autotopism L) : autoSigma L (autoSigma L x) = x :=
    DFunLike.congr_fun (autoSigma_sq (L := L)) x
  have hri (b : B) : (autoRho L).symm (π b) ∈ π.range := by
    have eq : (autoRho L).symm (π b) = autoRho L (autoRho L (π b)) := by
      apply (autoRho L).injective
      rw [MulEquiv.apply_symm_apply,cube]
    obtain ⟨c,hc⟩ := hrf b
    rw [eq, ← hc]
    exact hrf c
  have hsi (b : B) : (autoSigma L).symm (π b) ∈ π.range := by
    have eq : (autoSigma L).symm (π b) = autoSigma L (π b) := by
      apply (autoSigma L).injective
      rw [MulEquiv.apply_symm_apply,square]
    exact eq ▸ hsf b
  let r := liftImageAut π hinj (autoRho L) hrf hri
  let s := liftImageAut π hinj (autoSigma L) hsf hsi
  have eqr (b : B) : π (r b) = autoRho L (π b) := liftImageAut_apply .. 
  have eqs (b : B) : π (s b) = autoSigma L (π b) := liftImageAut_apply .. 
  refine ⟨r,s,fun i => hinj ((eqr _).trans (hr i)),fun i => hinj ((eqs _).trans (hs i)),?_,?_⟩
  · constructor
    · intro x; apply hinj; simp only [eqr,cube]
    · intro x; apply hinj; simp only [eqs,square]
    · intro x; apply hinj; simp only [eqr,eqs]
      exact DFunLike.congr_fun (autoSigma_mul_autoRho_sq (L := L)) (π x)
    · intro x; apply hinj
      simpa only [map_mul,map_inv,map_one,eqr,eqs] using auto_triId (π x)
  · apply translationModel_of_autotopisms r s π hinj eqr eqs
    intro x
    obtain ⟨g,hg⟩ := htrans x
    exact ⟨p g, by rw [hπp,hg]⟩

end Doro
