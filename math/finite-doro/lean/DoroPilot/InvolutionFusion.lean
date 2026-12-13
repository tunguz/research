import DoroPilot.InvolutionTranslation

/-! # Two standard ways to supply an involution translation

The first two lemmas accept the statements of `CFSG.ZStar.glauberman_zStar`
and `CFSG.FeitThompson.isSolvable_of_odd_natCard` in AxiomMath/CFSG.
The last proof uses only the fusion assertion for involutory automorphisms
of finite nonabelian simple groups.
-/

namespace Doro

theorem glaubermanZStar_of_isolated
    (h : ∀ (G : Type) [Group G] [Fintype G] (t : G), t ≠ 1 → t * t = 1 →
      (∀ g : G, (g * t * g⁻¹) * t = t * (g * t * g⁻¹) → g * t * g⁻¹ = t) →
      ∃ N : Subgroup G, N.Normal ∧ Odd (Nat.card N) ∧ ∀ g : G, g * t * g⁻¹ * t⁻¹ ∈ N) :
    GlaubermanZStar := by
  intro G _ _ t ht hi
  let _ := Fintype.ofFinite G
  apply h G t
  · intro e
    simp [e] at ht
  · rw [← pow_two, ← ht, pow_orderOf_eq_one]
  · intro g hg
    exact hi _ (isConj_iff.mpr ⟨g, rfl⟩) hg.symm

theorem simpleEvenOrder_of_odd_solvable
    (h : ∀ (G : Type) [Group G] [Finite G], Odd (Nat.card G) → Group.IsSolvable G) :
    SimpleEvenOrder := by
  intro B _ _ _ hn
  by_contra ho
  exact hn (isMulCommutative_iff.mpr (IsSimpleGroup.comm_iff_isSolvable.mpr
    (h B (Nat.not_even_iff_odd.mp ho))))

/-- Involutory automorphisms of nonabelian finite simple groups have a distinct,
commuting conjugate under the inner automorphism group. -/
def SimpleInvolutionFusion : Prop :=
  ∀ (B : Type) [Group B] [Finite B] [IsSimpleGroup B], ¬ IsMulCommutative B →
    ∀ s : MulAut B, orderOf s = 2 → ∃ g : B,
      let u := MulAut.conj g * s * (MulAut.conj g)⁻¹
      u ≠ s ∧ Commute s u

variable {B : Type} [Group B] [Finite B] [IsSimpleGroup B] {r s : MulAut B}

omit [Finite B] [IsSimpleGroup B] in
private theorem conjugate_reflection_prod (s : MulAut B) (g : B) :
    MulAut.conj g * s * (MulAut.conj g)⁻¹ * s⁻¹ =
      MulAut.conj (g * s g⁻¹) := by
  ext y
  simp only [MulAut.mul_apply, MulAut.conj_apply, MulAut.conj_inv_apply, map_mul,
    map_inv, MulAut.apply_inv_self, mul_inv_rev, inv_inv, mul_assoc]

theorem simpleInvolutionFusion_of_zStar (hZ : GlaubermanZStar) (hFT : SimpleEvenOrder) :
    SimpleInvolutionFusion := by
  intro G _ _ _ hn s hs
  have hs2 : s * s = 1 := by rw [← pow_two, ← hs, pow_orderOf_eq_one]
  have hne : s ≠ 1 := by intro e; simp [e] at hs
  obtain ⟨x, hx⟩ := exists_involution_translation hZ hFT hn
    (fun y => DFunLike.congr_fun hs2 y) hne
  let u := MulAut.conj x⁻¹ * s * (MulAut.conj x⁻¹)⁻¹
  have hu : u * s⁻¹ = MulAut.conj (x⁻¹ * s x) := by
    simpa only [inv_inv] using conjugate_reflection_prod s x⁻¹
  refine ⟨x⁻¹, ?_, ?_⟩
  · intro eq
    have hz : x⁻¹ * s x ∈ Subgroup.center G := by
      rw [Subgroup.mem_center_iff]
      intro y
      have ey := DFunLike.congr_fun (hu.symm.trans (mul_inv_eq_one.mpr eq)) y
      change (x⁻¹ * s x) * y * (x⁻¹ * s x)⁻¹ = y at ey
      exact ((mul_inv_eq_iff_eq_mul).mp ey).symm
    have hc : Subgroup.center G = ⊥ :=
      (IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center G)).resolve_right
        (fun e => hn (Subgroup.center_eq_top_iff.mp e))
    rw [hc, Subgroup.mem_bot] at hz
    simp [hz] at hx
  · have hu2 : u * u = 1 := by
      unfold u
      rw [← pow_two, conj_pow, pow_two, hs2, mul_one, mul_inv_cancel]
    have he : (u * s⁻¹)^2 = 1 := by rw [hu, ← map_pow, ← hx, pow_orderOf_eq_one, map_one]
    rw [pow_two, inv_eq_of_mul_eq_one_right hs2] at he
    have hsu := inv_eq_of_mul_eq_one_right he
    rw [mul_inv_rev, inv_eq_of_mul_eq_one_right hs2, inv_eq_of_mul_eq_one_right hu2] at hsu
    exact hsu

theorem exists_involution_translation_of_fusion (h : SimpleInvolutionFusion)
    (hn : ¬ IsMulCommutative B) (hs : ∀ x, s (s x) = x) (hne : s ≠ 1) :
    ∃ x : B, orderOf (x⁻¹ * s x) = 2 := by
  have hs2 : s^2 = 1 := by rw [pow_two]; exact MulEquiv.ext hs
  obtain ⟨g, hu, hc⟩ := h B hn s (orderOf_eq_prime hs2 hne)
  let u := MulAut.conj g * s * (MulAut.conj g)⁻¹
  have hprod : u * s⁻¹ = MulAut.conj (g * s g⁻¹) := conjugate_reflection_prod s g
  have hu2 : u^2 = 1 := by
    unfold u
    rw [conj_pow, hs2, mul_one, mul_inv_cancel]
  refine ⟨g⁻¹, ?_⟩
  rw [inv_inv]
  apply orderOf_eq_prime
  · have hp : MulAut.conj ((g * s g⁻¹)^2) = 1 := by
      rw [map_pow, ← hprod, hc.symm.inv_right.mul_pow, hu2, inv_pow, hs2, inv_one, mul_one]
    have hz : (g * s g⁻¹)^2 ∈ Subgroup.center B := by
      rw [Subgroup.mem_center_iff]
      intro y
      exact (mul_inv_eq_iff_eq_mul.mp (DFunLike.congr_fun hp y)).symm
    have hc' : Subgroup.center B = ⊥ :=
      (IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center B)).resolve_right
        (fun e => hn (Subgroup.center_eq_top_iff.mp e))
    rw [hc', Subgroup.mem_bot] at hz
    exact hz
  · intro e
    rw [e, map_one] at hprod
    exact hu (mul_inv_eq_one.mp hprod)

theorem exists_moved_involution_of_fusion (h : SimpleInvolutionFusion)
    (hn : ¬ IsMulCommutative B) (T : AutomorphismTriality r s)
    (hm : ∃ x, r x ≠ x ∨ s x ≠ x) :
    ∃ t : B, orderOf t = 2 ∧ ¬ IsConj (r t) t :=
  T.moved_of_involution hm (exists_involution_translation_of_fusion h hn T.square)

end Doro
