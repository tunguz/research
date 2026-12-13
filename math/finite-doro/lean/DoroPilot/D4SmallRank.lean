import DoroPilot.D4RankShift
import DoroPilot.D4Center

/-!
# Small representatives up to sign

For an involution T on the vector space, im(−T−1) lies in ker(T−1),
with equality in characteristic different from two. This reduces odd
displacement rank to one or three after passing to the projective group.
-/

namespace Doro.D4

variable {F : Type*} [Field F]

private theorem opposite_rank (L : Vector F →ₗ[F] Vector F)
    (h : ∀ v, L (L v) = v)
    (ho : Odd (Module.finrank F (LinearMap.range (L - LinearMap.id))))
    (large : 4 < Module.finrank F (LinearMap.range (L - LinearMap.id))) :
    Module.finrank F (LinearMap.range (-L - LinearMap.id)) = 1 ∨
    Module.finrank F (LinearMap.range (-L - LinearMap.id)) = 3 := by
  have incl : LinearMap.range (-L - LinearMap.id) ≤ LinearMap.ker (L - LinearMap.id) := by
    rintro _ ⟨v,rfl⟩
    rw [LinearMap.mem_ker]
    simp only [LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.id_apply, map_sub, map_neg, h]
    abel
  have dim := LinearMap.finrank_range_add_finrank_ker (L - LinearMap.id)
  rw [Module.finrank_pi, Fintype.card_fin] at dim
  have htwo : (2 : F) ≠ 0 := by
    intro e
    have eq : -L = L := by
      have a : L + L = 0 := by rw [← two_smul F, e, zero_smul]
      exact neg_eq_of_add_eq_zero_left a
    rw [eq] at incl
    have := Submodule.finrank_mono incl
    omega
  have eq : LinearMap.range (-L - LinearMap.id) = LinearMap.ker (L - LinearMap.id) := by
    apply le_antisymm incl
    intro v hv
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hv
    refine ⟨-((2 : F)⁻¹ • v), ?_⟩
    rw [LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.id_apply, map_neg, map_smul,
      hv, neg_neg, sub_neg_eq_add, ← two_smul F, smul_inv_smul₀ htwo]
  rw [eq]
  obtain ⟨k,hk⟩ := ho
  omega

private theorem apply_negative_sign (x z : elementary F) (hz : ∀ v, z.val v = -v)
    (L : Vector F →ₗ[F] Vector F) (hL : ∀ v, L v = (x.val * signedSwap F) v)
    (hsq : (x.val * signedSwap F) ^ 2 = 1)
    (ho : Odd (rankShift x)) (large : 4 < rankShift x) :
    ((z*x).val * signedSwap F) ^ 2 = 1 ∧
    (rankShift (z*x) = 1 ∨ rankShift (z*x) = 3) := by
  have h : ∀ v, L (L v) = v := by
    intro v
    rw [hL, hL, ← Equiv.Perm.mul_apply, ← pow_two, hsq]
    rfl
  have neg : ∀ v, (-L) v = ((z*x).val * signedSwap F) v := by
    intro v
    simp only [LinearMap.neg_apply, hL, Subgroup.coe_mul, Equiv.Perm.mul_apply, hz]
  constructor
  · rw [pow_two]
    apply Equiv.ext
    intro v
    rw [Equiv.Perm.mul_apply, ← neg, ← neg]
    simp only [LinearMap.neg_apply, map_neg, h, neg_neg]
    rfl
  · rw [rankShift_eq x L hL] at ho large
    rw [rankShift_eq (z*x) (-L) neg]
    exact opposite_rank L h ho large

/-- Choose one of the two scalar signs so that the displacement rank of
the resulting involution is either one or three. -/
theorem small_rank (x : elementary F) (hsq : (x.val * signedSwap F) ^ 2 = 1)
    (ho : Odd (rankShift x)) :
    ∃ z : elementary F, (z = 1 ∨ z = negIdentity F) ∧
      ((z*x).val * signedSwap F) ^ 2 = 1 ∧ (rankShift (z*x) = 1 ∨ rankShift (z*x) = 3) := by
  by_cases large : 4 < rankShift x
  · obtain ⟨L,hL,_⟩ := elementary_signedSwap_det x
    exact ⟨negIdentity F, Or.inr rfl,
      apply_negative_sign x _ negIdentity_apply L hL hsq ho large⟩
  · refine ⟨1, Or.inl rfl, ?_⟩
    rw [one_mul]
    obtain ⟨k,hk⟩ := ho
    exact ⟨hsq, by omega⟩

end Doro.D4
