import DoroPilot.D4Eichler

/-!
# Witt extension for the split eight-dimensional space

Move one vector at a time while fixing the portion on which the embedding
already agrees with the identity. For a singular difference use two
reflections or an Eichler transformation. This works also in characteristic two.
-/

namespace Doro.D4

variable {F : Type*} [Field F]

theorem SymmetryWord.mul {p q : Equiv.Perm (Vector F)}
    (hp : SymmetryWord p) (hq : SymmetryWord q) : SymmetryWord (p*q) := by
  induction hp with
  | one => simpa
  | cons h _ ih => rw [mul_assoc]; exact .cons h ih

theorem reflection_step (v : Vector F) (h : form v ≠ 0) :
    ∃ p : Vector F ≃ₗ[F] Vector F, SymmetryWord p.symm.toEquiv ∧
      (∀ x, form (p x) = form x) ∧ ∀ x, p x = x - (pairing F v x / form v) • v := by
  let L := (LinearMap.id : Vector F →ₗ[F] Vector F) -
    ((form v)⁻¹ • pairing F v).smulRight v
  have e (x) : L x = x - (pairing F v x / form v) • v := by
    simp [L, div_eq_mul_inv, mul_comm]
  have hh (x) : L (L x) = x := by
    rw [e, e, map_sub, map_smul, smul_eq_mul, pairing_self]
    have he : (pairing F v x - pairing F v x / form v * (2 * form v)) / form v =
        -(pairing F v x / form v) := by field_simp; ring
    rw [he, neg_smul]; abel
  let p : Vector F ≃ₗ[F] Vector F := { L with invFun := L, left_inv := hh, right_inv := hh }
  refine ⟨p, ?_, ?_, e⟩
  · have hw := SymmetryWord.cons (show IsSymmetry p.symm.toEquiv v from ⟨h,e⟩) .one
    rwa [mul_one] at hw
  · intro x
    rw [show p x = _ from e x, form_sub, form_smul, map_smul, smul_eq_mul, pairing_comm x]
    field_simp
    ring

private def perpendicular (W : Submodule F (Vector F)) (v : Vector F) : Prop :=
  ∀ z ∈ W, pairing F v z = 0

private theorem separate {W : Submodule F (Vector F)} {x : Vector F} (hx : x ∉ W) :
    ∃ v, perpendicular W v ∧ pairing F v x ≠ 0 := by
  obtain ⟨f,hf,hm⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
  obtain ⟨v,hv⟩ := (duality F).surjective f
  change pairing F v = f at hv
  refine ⟨v,?_,by rw [hv]; exact hf⟩
  intro z hz
  rw [hv, ← Submodule.mem_bot F, ← hm]
  exact ⟨z,hz,rfl⟩

private theorem separate_pair {W : Submodule F (Vector F)} {x y : Vector F}
    (hx : x ∉ W) (hy : y ∉ W) :
    ∃ v, perpendicular W v ∧ pairing F v x ≠ 0 ∧ pairing F v y ≠ 0 := by
  obtain ⟨v,hv,hx'⟩ := separate hx
  obtain ⟨w,hw,hy'⟩ := separate hy
  by_cases h : pairing F v y = 0
  · by_cases k : pairing F w x = 0
    · refine ⟨v+w,fun z hz => ?_, ?_, ?_⟩
      · rw [map_add, LinearMap.add_apply, hv z hz, hw z hz, zero_add]
      · rwa [map_add, LinearMap.add_apply, k, add_zero]
      · rwa [map_add, LinearMap.add_apply, h, zero_add]
    · exact ⟨w,hw,k,hy'⟩
  exact ⟨v,hv,hx',h⟩

private def Move (W : Submodule F (Vector F)) (x y : Vector F) : Prop :=
  ∃ p : Vector F ≃ₗ[F] Vector F, SymmetryWord p.symm.toEquiv ∧
    (∀ z, form (p z) = form z) ∧ (∀ z ∈ W, p z = z) ∧ p x = y

private theorem move_reflect {W : Submodule F (Vector F)} {x y : Vector F}
    (h : form x = form y) (hd : perpendicular W (x-y)) (hne : form (x-y) ≠ 0) :
    Move W x y := by
  obtain ⟨p,hw,hp,e⟩ := reflection_step _ hne
  refine ⟨p,hw,hp,fun z hz => ?_,?_⟩
  · rw [e,hd z hz,zero_div,zero_smul,sub_zero]
  · have he : pairing F (x-y) x = form (x-y) := by
      rw [map_sub, LinearMap.sub_apply, pairing_self,form_sub,h,pairing_comm y]; ring
    rw [e,he,div_self hne,one_smul]; abel

private theorem move_twice {W : Submodule F (Vector F)} {x y : Vector F}
    (h : form x = form y) (hd : perpendicular W (x-y)) (hz : form (x-y) = 0)
    (v : Vector F) (hw : perpendicular W v) (hn : form v ≠ 0)
    (hx : pairing F v x ≠ 0) (hy : pairing F v y ≠ 0) : Move W x y := by
  obtain ⟨p,wp,hp,e⟩ := reflection_step _ hn
  have hd' : perpendicular W (p x-y) := by
    intro z hmem
    rw [e, sub_right_comm, map_sub, LinearMap.sub_apply, hd z hmem, map_smul,
      LinearMap.smul_apply, hw z hmem, smul_zero, sub_zero]
  have he : form (p x-y) = pairing F v x / form v * pairing F v y := by
    rw [e, sub_right_comm, form_sub, hz, form_smul, map_smul, smul_eq_mul,
      pairing_comm (x-y), map_sub]
    field_simp; ring
  obtain ⟨q,wq,hq,f,g⟩ := move_reflect ((hp _).trans h) hd'
    (he.symm ▸ mul_ne_zero (div_ne_zero hx hn) hy)
  refine ⟨p.trans q,wp.mul wq,fun z => (hq _).trans (hp z),fun z hmem => ?_,g⟩
  rw [LinearEquiv.trans_apply,e,hw z hmem,zero_div,zero_smul,sub_zero,f z hmem]

private theorem move_one {W : Submodule F (Vector F)} {x y : Vector F}
    (h : form x = form y) (hd : perpendicular W (x-y)) (hx : x ∉ W) (hy : y ∉ W) :
    Move W x y := by
  by_cases hz : form (x-y) = 0
  · obtain ⟨v,hw,hvx,hvy⟩ := separate_pair hx hy
    have dx : pairing F (x-y) x = 0 := by
      rw [map_sub, LinearMap.sub_apply, pairing_self, pairing_comm y]
      rw [form_sub] at hz; linear_combination hz + h
    have dy : pairing F (x-y) y = 0 := by
      rw [map_sub, LinearMap.sub_apply, pairing_self]
      rw [form_sub] at hz; linear_combination h - hz
    by_cases hv : form v = 0
    · by_cases e : pairing F v (x-y) = 0
      · let u := (-(pairing F v x)⁻¹) • v
        have hu : form u = 0 := by rw [form_smul,hv,mul_zero]
        have du : pairing F (x-y) u = 0 := by rw [map_smul,pairing_comm (x-y),e,smul_zero]
        obtain ⟨p,_,wp,hp,f⟩ := eichler_word (x-y) u hz hu du
        refine ⟨p,wp,hp,fun z hmem => ?_,?_⟩
        · have uz : pairing F u z = 0 := by
            rw [map_smul,LinearMap.smul_apply,hw z hmem,smul_zero]
          rw [f,uz,hd z hmem,zero_smul,zero_smul,add_zero,sub_zero]
        · have ux : pairing F u x = -1 := by
            rw [map_smul,LinearMap.smul_apply,smul_eq_mul,neg_mul,inv_mul_cancel₀ hvx]
          rw [f,ux,dx,zero_smul,neg_one_smul]; abel
      · apply move_twice h hd hz (v + (x-y))
        · intro z hmem
          rw [map_add,LinearMap.add_apply,hw z hmem,hd z hmem,zero_add]
        · rwa [pairing_def,hv,hz,sub_zero,sub_zero] at e
        · rwa [map_add,LinearMap.add_apply,dx,add_zero]
        · rwa [map_add,LinearMap.add_apply,dy,add_zero]
    exact move_twice h hd hz v hw hv hvx hvy
  exact move_reflect h hd hz

/-- Extend an arbitrary isometric embedding, even with degenerate domain,
by a product of symmetries of the ambient hyperbolic space. -/
theorem extend_isometry (U : Submodule F (Vector F)) (f : U →ₗ[F] Vector F)
    (inj : Function.Injective f) (iso : ∀ x, form (f x) = form x.val) :
    ∃ g : Vector F ≃ₗ[F] Vector F, SymmetryWord g.toEquiv ∧ (∀ z, form (g z) = form z) ∧
      ∀ z : U, g z.val = f z := by
  let fixed (j : U →ₗ[F] Vector F) := (j - U.subtype).ker
  have mem (j : U →ₗ[F] Vector F) (x) : x ∈ fixed j ↔ j x = x.val :=
    LinearMap.mem_ker.trans sub_eq_zero
  let d (j : U →ₗ[F] Vector F) := Module.finrank F U - Module.finrank F (fixed j)
  induction hn : d f using Nat.strong_induction_on generalizing f with
  | ind n ih =>
    by_cases h : ∃ x : U, f x ≠ x.val
    · obtain ⟨x,hx⟩ := h
      let W := (fixed f).map U.subtype
      have h1 : f x ∉ W := by
        rintro ⟨z,hz,h⟩
        have eq := ((mem f z).mp hz).trans h
        exact hx (inj eq ▸ (mem f z).mp hz)
      have h2 : x.val ∉ W := by
        rintro ⟨z,hz,h⟩
        exact hx ((show z = x from Subtype.ext h) ▸ (mem f z).mp hz)
      have perp : perpendicular W (f x - x.val) := by
        rintro _ ⟨z,hz,rfl⟩
        have p : pairing F (f x) (f z) = pairing F x.val z.val := by
          rw [pairing_def, ← map_add, iso, iso, iso, pairing_def]; rfl
        rw [(mem f z).mp hz] at p
        rw [map_sub,LinearMap.sub_apply]
        exact sub_eq_zero.mpr p
      obtain ⟨p,wp,hp,hf,he⟩ := move_one (iso x) perp h1 h2
      let j := p.toLinearMap.comp f
      have lt : fixed f < fixed j := by
        refine lt_of_le_not_ge (fun z hz => (mem _ _).mpr ?_) ?_
        · change p (f z) = z.val
          rw [(mem _ _).mp hz]
          exact hf _ ⟨z,hz,rfl⟩
        · exact fun r => hx ((mem _ _).mp (r ((mem _ _).mpr he)))
      have hd : d j < n := by
        have hlt := Submodule.finrank_lt_finrank_of_lt lt
        have hu := Submodule.finrank_le (fixed j)
        rw [← hn]; unfold d; omega
      obtain ⟨g,wg,hg,eg⟩ := ih _ hd j (p.injective.comp inj)
        (fun z => (hp _).trans (iso z)) rfl
      refine ⟨g.trans p.symm,wp.mul wg,fun z => ?_,fun z => ?_⟩
      · exact (hp (p.symm (g z))).symm.trans (by rw [p.apply_symm_apply,hg])
      · rw [LinearEquiv.trans_apply,eg]
        exact p.symm_apply_apply (f z)
    · push Not at h
      exact ⟨LinearEquiv.refl F _,.one,fun _ => rfl,fun z => (h z).symm⟩

/-- The full-space instance gives orthogonal generation by symmetries. -/
theorem orthogonalGeneration (F : Type*) [Field F] : OrthogonalGeneration F := by
  intro g hg
  let U : Submodule F (Vector F) := ⊤
  obtain ⟨p,w,_,e⟩ := extend_isometry U (g.toLinearMap.comp U.subtype)
    (g.injective.comp Subtype.val_injective) (fun z => hg z.val)
  have he : p.toEquiv = g.toEquiv := Equiv.ext (fun x => e ⟨x,Submodule.mem_top⟩)
  exact he ▸ w

end Doro.D4
