import DoroPilot.D4VectorSymmetry

/-!
# A symmetry changes the displacement rank by one

For an isometry L the range of L − I is the annihilator of its fixed space
under the polar pairing. Multiplying by a symmetry in that range increases
the fixed dimension by one. Otherwise the reverse operation does so.
-/

namespace Doro.D4

variable {F : Type*} [Field F] {u : Vector F} {L M : Vector F →ₗ[F] Vector F}

open Module

private theorem preserve_pairing (h : ∀ v, form (L v) = form v) (x y : Vector F) :
    pairing F (L x) (L y) = pairing F x y := by
  rw [pairing_def, ← map_add, h, h, h, pairing_def]

theorem range_of_annihilates (h : ∀ v, form (L v) = form v)
    (hf : ∀ v, L v = v → pairing F u v = 0) : u ∈ LinearMap.range (L - LinearMap.id) := by
  have onto : Function.Surjective L := by
    apply LinearMap.injective_iff_surjective.mp
    intro a b hab
    apply pairing_injective
    apply LinearMap.ext
    intro v
    rw [← preserve_pairing h a v, ← preserve_pairing h b v, hab]
  have ann : (pairing F u).comp L ∈ (L - LinearMap.id).dualMap.range := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    intro v hv
    have e : L v = v := sub_eq_zero.mp (LinearMap.mem_ker.mp hv)
    rw [LinearMap.comp_apply, e, hf v e]
  obtain ⟨f,hf'⟩ := ann
  obtain ⟨w,hw⟩ := (duality F).surjective f
  change pairing F w = f at hw
  rw [← hw] at hf'
  refine ⟨-w, ?_⟩
  apply pairing_injective
  apply LinearMap.ext
  intro z
  obtain ⟨v,rfl⟩ := onto z
  have e : pairing F w (L v - v) = pairing F u (L v) := DFunLike.congr_fun hf' v
  simp only [LinearMap.sub_apply, LinearMap.id_apply, map_neg, LinearMap.neg_apply,
    map_sub, preserve_pairing h, ← e]
  abel

theorem rank_drop (hu : form u = 1) (h : ∀ v, form (L v) = form v)
    (e : ∀ v, M v = symmetry u (L v)) (hr : u ∈ LinearMap.range (L - LinearMap.id)) :
    finrank F (LinearMap.range (L - LinearMap.id)) =
      finrank F (LinearMap.range (M - LinearMap.id)) + 1 := by
  obtain ⟨y,hy⟩ := hr
  change L y - y = u at hy
  have ne : u ≠ 0 := by intro hz; simp [hz, form] at hu
  have lt : (L - LinearMap.id).ker < (M - LinearMap.id).ker := by
    simp only [lt_iff_le_not_ge, show ∀ P Q : Submodule F (Vector F), (P ≤ Q) ↔ ∀ ⦃x⦄, x ∈ P → x ∈ Q from fun _ _ => Iff.rfl, LinearMap.mem_ker, LinearMap.sub_apply,
      LinearMap.id_apply, sub_eq_zero]
    constructor
    · intro v hv
      have orth : pairing F u v = 0 := by
        rw [← hy, map_sub, LinearMap.sub_apply, ← preserve_pairing h y v, hv, sub_self]
      rw [e, hv, symmetry_apply, orth, zero_smul, sub_zero]
    · intro hs
      have f : pairing F u (L y) = 1 := by
        have ht := hu
        rw [← hy, form_sub, h] at ht
        rw [← hy, map_sub, LinearMap.sub_apply, pairing_self, h, pairing_comm y]
        linear_combination ht
      apply ne
      rw [← hy, hs (x := y) (by rw [e, symmetry_apply, f, one_smul, ← hy]; abel), sub_self]
  have inc : LinearMap.range (L - LinearMap.id) ≤
      LinearMap.range (M - LinearMap.id) ⊔ Submodule.span F {u} := by
    rintro _ ⟨v,rfl⟩
    refine Submodule.mem_sup.mpr ⟨_, ⟨v,rfl⟩, _, Submodule.mem_span_singleton.mpr
      ⟨pairing F u (L v),rfl⟩, ?_⟩
    rw [LinearMap.sub_apply, LinearMap.sub_apply, e, symmetry_apply]
    abel
  have a := Submodule.finrank_mono inc
  have b := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range (M - LinearMap.id)) (Submodule.span F {u})
  rw [finrank_span_singleton ne] at b
  have c := Submodule.finrank_lt_finrank_of_lt lt
  have d := (L - LinearMap.id).finrank_range_add_finrank_ker
  have g := (M - LinearMap.id).finrank_range_add_finrank_ker
  omega

/-- Multiplying an isometry by a norm-one symmetry changes its displacement rank by one. -/
theorem rank_symmetry (hu : form u = 1) (h : ∀ v, form (L v) = form v)
    (e : ∀ v, M v = symmetry u (L v)) :
    finrank F (LinearMap.range (L - LinearMap.id)) =
      finrank F (LinearMap.range (M - LinearMap.id)) + 1 ∨
    finrank F (LinearMap.range (M - LinearMap.id)) =
      finrank F (LinearMap.range (L - LinearMap.id)) + 1 := by
  by_cases hf : ∀ v, L v = v → pairing F u v = 0
  · exact Or.inl (rank_drop hu h e (range_of_annihilates h hf))
  push Not at hf
  obtain ⟨v,hv,hne⟩ := hf
  right
  apply rank_drop hu (fun z => by rw [e, symmetry_form hu, h])
    (fun z => by rw [e, symmetry_involutive hu])
  refine ⟨(-(pairing F u v))⁻¹ • v, ?_⟩
  rw [map_smul, LinearMap.sub_apply, LinearMap.id_apply, e, hv, symmetry_apply,
    show v - pairing F u v • u - v = -(pairing F u v) • u by rw [neg_smul]; abel,
    inv_smul_smul₀ (neg_ne_zero.mpr hne)]

end Doro.D4
