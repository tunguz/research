import DoroPilot.D4OrthogonalSquare

/-!
# Norms represented on large fixed spaces

Any subspace of dimension greater than four contains a singular vector
outside its polar radical. Varying its coefficient gives every norm,
including in characteristic two.
-/

namespace Doro.D4

open Module

variable {F : Type*} [Field F]

private theorem exists_singular_pair (W : Submodule F (Vector F)) (hW : 4 < finrank F W) :
    ∃ e ∈ W, form e = 0 ∧ ∃ w ∈ W, pairing F e w ≠ 0 := by
  let P : Vector F →ₗ[F] (Fin 4 → F) :=
    LinearMap.pi fun i => LinearMap.proj (![4, 5, 6, 7] i)
  let E := LinearMap.ker P
  have hs (e : Vector F) (he : e ∈ E) : form e = 0 := by
    have hz := LinearMap.mem_ker.mp he
    have h4 : e 4 = 0 := congrFun hz 0
    have h5 : e 5 = 0 := congrFun hz 1
    have h6 : e 6 = 0 := congrFun hz 2
    have h7 : e 7 = 0 := congrFun hz 3
    simp [form, h4, h5, h6, h7]
  have hv : finrank F (Vector F) = 8 := by simp [Vector]
  have he : 4 ≤ finrank F E := by
    have hp := P.finrank_range_add_finrank_ker
    have hr := (LinearMap.range P).finrank_le
    rw [hv] at hp
    simp only [finrank_pi, Fintype.card_fin] at hr
    unfold E
    omega
  by_contra! h
  have inc : (W ⊓ E).map (duality F).toLinearMap ≤ (W ⊔ E).dualAnnihilator := by
    rintro _ ⟨e, ⟨hew, hee⟩, rfl⟩
    rw [Submodule.mem_dualAnnihilator]
    intro v hv
    obtain ⟨w, hw, u, hu, rfl⟩ := Submodule.mem_sup.mp hv
    change pairing F e (w + u) = 0
    rw [map_add, h e hew (hs e hee) w hw, zero_add]
    change form (e + u) - form e - form u = 0
    rw [hs _ (E.add_mem hee hu), hs _ hee, hs _ hu, sub_zero, sub_zero]
  have hi := Submodule.finrank_mono inc
  rw [LinearEquiv.finrank_map_eq] at hi
  have hd := Subspace.finrank_add_finrank_dualAnnihilator_eq (W ⊔ E)
  have hf := W.finrank_sup_add_finrank_inf_eq E
  omega

/-- A kernel of codimension at most three represents every norm. -/
theorem exists_norm_in_ker {M : Type*} [AddCommGroup M] [Module F M]
    (L : Vector F →ₗ[F] M) (h : finrank F (LinearMap.range L) < 4) (a : F) :
    ∃ v : Vector F, L v = 0 ∧ form v = a := by
  let W := LinearMap.ker L
  have hW : 4 < finrank F W := by
    have hr := L.finrank_range_add_finrank_ker
    rw [show finrank F (Vector F) = 8 from by simp [Vector]] at hr
    unfold W
    omega
  obtain ⟨e, he, hq, w, hw, hp⟩ := exists_singular_pair W hW
  let t := (a - form w) / pairing F e w
  refine ⟨t • e + w, ?_, ?_⟩
  · exact LinearMap.mem_ker.mp (W.add_mem (W.smul_mem t he) hw)
  · have hz : form (t • e) = 0 := by
      rw [show form (t • e) = t ^ 2 * form e from by simp [form]; ring, hq, mul_zero]
    have ht : pairing F (t • e) w = a - form w := by
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
      exact div_mul_cancel₀ _ hp
    change form (t • e + w) - form (t • e) - form w = a - form w at ht
    rw [hz, sub_zero] at ht
    exact sub_left_inj.mp ht

/-- A linear map differing from the identity by rank at most three fixes
a vector of any prescribed norm. No isometry hypothesis is required. -/
theorem exists_fixed_norm (L : Vector F →ₗ[F] Vector F)
    (h : finrank F (LinearMap.range (L - LinearMap.id)) < 4) (a : F) :
    ∃ v : Vector F, L v = v ∧ form v = a := by
  obtain ⟨v, hv, hq⟩ := exists_norm_in_ker _ h a
  exact ⟨v, sub_eq_zero.mp hv, hq⟩

/-- Two vectors always have a common perpendicular of norm one. -/
theorem exists_unit_perp (v w : Vector F) :
    ∃ u : Vector F, form u = 1 ∧ pairing F v u = 0 ∧ pairing F w u = 0 := by
  let L := (pairing F v).prod (pairing F w)
  have h : finrank F (LinearMap.range L) < 4 := by
    exact lt_of_le_of_lt (LinearMap.range L).finrank_le (by simp)
  obtain ⟨u, hu, hq⟩ := exists_norm_in_ker L h 1
  exact ⟨u, hq, congrArg Prod.fst hu, congrArg Prod.snd hu⟩

end Doro.D4
