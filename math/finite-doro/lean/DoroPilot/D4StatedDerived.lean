import DoroPilot.D4OrthogonalGeneration

/-!
# The elementary group equals the derived orthogonal group

AxiomMath's classical group catalogue presents Ω as the commutator subgroup
of the full isometry group. The elementary description used for the pinning
agrees over all fields, by generation by symmetries in one direction and the
four-symmetry expressions for elementary steps in the other.
-/

namespace Doro.D4

open scoped commutatorElement
variable {F : Type*} [Field F]

/-- The full orthogonal group in the permutation representation of the vector space. -/
def orthogonalPerm (F : Type*) [Field F] : Subgroup (Equiv.Perm (Vector F)) where
  carrier := {p | (∃ L : Vector F →ₗ[F] Vector F, ∀ v, L v = p v) ∧ ∀ v, form (p v) = form v}
  one_mem' := ⟨⟨LinearMap.id, fun _ => rfl⟩, fun _ => rfl⟩
  mul_mem' := by
    rintro p q ⟨⟨L,hL⟩,hp⟩ ⟨⟨M,hM⟩,hq⟩
    exact ⟨⟨L.comp M, by intro x; rw [LinearMap.comp_apply,hL,hM]; rfl⟩,
      fun v => (hp _).trans (hq v)⟩
  inv_mem' := by
    rintro p ⟨⟨L,hL⟩,hp⟩
    let e := LinearEquiv.ofBijective L (by rw [funext hL]; exact p.bijective)
    refine ⟨⟨e.symm.toLinearMap, ?_⟩,?_⟩
    · intro v
      apply p.injective
      rw [← hL]
      exact (e.apply_symm_apply v).trans (p.apply_symm_apply v).symm
    · intro v
      exact (hp _).symm.trans (congrArg form (p.apply_symm_apply v))

theorem elementary_le_orthogonalPerm : elementary F ≤ orthogonalPerm F := by
  intro p hp
  obtain ⟨L,hL,_,hf⟩ := elementary_det ⟨p,hp⟩
  exact ⟨⟨L,hL⟩, fun v => (congrArg form (hL v)).symm.trans (hf v)⟩

private theorem commutator_mem_elementary {g h : Equiv.Perm (Vector F)}
    (hh : h ∈ orthogonalPerm F) (w : SymmetryWord g) : ⁅g,h⁆ ∈ elementary F := by
  induction w with
  | one => simp
  | @cons r p v hr _ ih =>
    let k := p * h * p⁻¹
    have hk : k ∈ orthogonalPerm F := by
      have hc := (orthogonalPerm F).mul_mem (elementary_le_orthogonalPerm ih) hh
      rwa [commutatorElement_def, inv_mul_cancel_right] at hc
    obtain ⟨⟨L,hL⟩,hf⟩ := hk
    have ht := hr.map k L hL 1 one_ne_zero (by intro x; rw [one_mul]; exact hf x)
    have e : ⁅r*p,h⁆ = r * (k*r*k⁻¹)⁻¹ * ⁅p,h⁆ := by
      unfold k
      rw [commutatorElement_def, commutatorElement_def]
      group
    rw [e]
    exact (elementary F).mul_mem (hr.same_coset ht (hf v)) ih

private theorem symmetry_unit_conjugate {u : Vector F} (hu : form u = 1) :
    ∃ g ∈ orthogonalPerm F, ∀ x, (g * signedSwap F * g⁻¹) x = symmetry u x := by
  obtain ⟨g,rfl⟩ := transitive_on_unit u hu (fun z => ∃ g : elementary F, g.val base = z)
    ⟨1,rfl⟩ (by rintro i j t _ ⟨g,rfl⟩; exact ⟨root i j t * g,rfl⟩)
  have hg := elementary_le_orthogonalPerm g.property
  obtain ⟨L,hL⟩ := hg.1
  have h := (signedSwap_isSymmetry F).map g.val L hL 1 one_ne_zero
    (by intro x; rw [one_mul]; exact hg.2 x)
  refine ⟨g.val,hg,fun x => ?_⟩
  rw [h.2 x, hu, div_one, symmetry_apply]

private theorem pair_mem_derived {u v : Vector F} (hu : form u = 1) (hv : form v = 1) :
    ∃ p ∈ ⁅orthogonalPerm F, orthogonalPerm F⁆, ∀ x, p x = symmetry u (symmetry v x) := by
  obtain ⟨g,hg,eg⟩ := symmetry_unit_conjugate hu
  obtain ⟨k,hk,ek⟩ := symmetry_unit_conjugate hv
  have hs : signedSwap F ∈ orthogonalPerm F := by
    obtain ⟨L,e,_⟩ := signedSwap_det F
    exact ⟨⟨L,e⟩,signedSwap_form⟩
  let O := orthogonalPerm F
  have hd := Subgroup.commutator_mem_commutator (O.mul_mem hg (O.inv_mem hk))
    (O.mul_mem (O.mul_mem hk hs) (O.inv_mem hk))
  refine ⟨_,hd,fun x => ?_⟩
  have e : ⁅g * k⁻¹,k * signedSwap F * k⁻¹⁆ =
      (g * signedSwap F * g⁻¹) * (k * signedSwap F * k⁻¹) := by
    rw [commutatorElement_def, mul_inv_rev (k * signedSwap F) k⁻¹,
        mul_inv_rev k (signedSwap F), signedSwap_inv]
    group
  rw [e,Equiv.Perm.mul_apply,eg,ek]

theorem orthogonalPerm_derived_eq (F : Type*) [Field F] :
    ⁅orthogonalPerm F, orthogonalPerm F⁆ = elementary F := by
  apply le_antisymm
  · apply Subgroup.commutator_le.mpr
    rintro p ⟨⟨L,hL⟩,hp⟩ q hq
    let e := LinearEquiv.ofBijective L (by rw [funext hL]; exact p.bijective)
    have he : e.toEquiv = p := Equiv.ext hL
    apply commutator_mem_elementary hq
    rw [← he]
    exact orthogonalGeneration F e (fun x => (congrArg form (hL x)).trans (hp x))
  · apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i,j,t,rfl⟩
    by_cases h : i.val % 4 = j.val % 4
    · rw [show stepPerm i j t = 1 by apply Equiv.ext; intro v; simp [stepPerm,step,h]]
      exact Subgroup.one_mem _
    obtain ⟨a,b,c,d,ha,hb,hc,hd,e⟩ := step_four_symmetries i j t h
    obtain ⟨p,hp,ep⟩ := pair_mem_derived ha hb
    obtain ⟨q,hq,eq⟩ := pair_mem_derived hc hd
    have hstep : stepPerm i j t = p*q := by
      apply Equiv.ext
      intro v
      rw [Equiv.Perm.mul_apply,ep,eq]
      exact e v
    rw [hstep]
    exact Subgroup.mul_mem _ hp hq

end Doro.D4
