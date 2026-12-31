import Turns.ReversalPolesSpatialBase

/-!
# Extending the spatial constant term across the inverted length variable

Only the length variable is inverted, hence clearing a denominator is an
ordinary shift of all coefficients. The spatial variables remain Laurent
polynomials in every degree. The construction works over any commutative
coefficient ring.
-/

noncomputable section
namespace Turns.Reversal.Spatial
open PowerSeries RepeatDegree

variable (K : Type*) [CommRing K]

theorem inc_injective : Function.Injective (inc K) := by
  intro f g h
  obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq (X : K⟦X⟧) (S := L K) h
  exact PowerSeries.mul_X_pow_injective (k := n) (by simpa only [mul_comm _ (X^n)] using hn)

theorem inc3_injective : Function.Injective (inc3 K) :=
  inc_injective (LaurentPolynomial (LaurentPolynomial (LaurentPolynomial K)))

private theorem shift (f : Three K) (n : ℕ) :
    ct3 (f * X ^ n) = ct3 f * X ^ n := by
  simp only [ct3, projectAxis_mul_Xpow]

private def raw (z : L3 K) : L K :=
  let d := IsLocalization.Away.sec (X : Three K) z
  inc K (ct3 d.1) * IsLocalization.Away.invSelf (S := L K) (X : K⟦X⟧) ^ d.2

private theorem eq_shift (z : L3 K) (n : ℕ) (f : Three K)
    (h : z * inc3 K X ^ n = inc3 K f) :
    raw K z * inc K X ^ n = inc K (ct3 f) := by
  let d := IsLocalization.Away.sec (X : Three K) z
  have hd : z * inc3 K X ^ d.2 = inc3 K d.1 := by
    rw [← map_pow]
    exact IsLocalization.Away.sec_spec (X : Three K) z
  have hf : f * X ^ d.2 = d.1 * X ^ n := by
    apply inc3_injective K
    rw [map_mul,map_mul,map_pow,map_pow,← h,← hd,mul_right_comm]
  have hr : raw K z * inc K X ^ d.2 = inc K (ct3 d.1) := by
    have hu : inc K X * IsLocalization.Away.invSelf (S := L K) (X : K⟦X⟧) = 1 :=
      IsLocalization.Away.mul_invSelf _
    unfold raw
    dsimp only
    rw [mul_assoc,mul_comm _ (inc K X ^ d.2),← mul_pow,hu,one_pow,mul_one]
  have hu : IsUnit (inc K X ^ d.2) := IsLocalization.Away.algebraMap_pow_isUnit _ _
  apply hu.mul_left_inj.mp
  rw [mul_right_comm,hr,← map_pow,← map_mul,← shift,← hf,shift,map_mul,map_pow]

def ct : L3 K →+ L K where
  toFun := raw K
  map_zero' := by
    have hz : ct3 (0 : Three K) = 0 := by
      have h := ct3_add (0 : Three K) 0
      rw [add_zero,eq_comm,add_eq_left] at h
      exact h
    simpa only [pow_zero,mul_one,hz,map_zero] using
      eq_shift K 0 0 0 (by rw [zero_mul,map_zero])
  map_add' z w := by
    obtain ⟨n,f,hf⟩ := IsLocalization.Away.surj (X : Three K) z
    obtain ⟨m,g,hg⟩ := IsLocalization.Away.surj (X : Three K) w
    change z * inc3 K X ^ n = inc3 K f at hf
    change w * inc3 K X ^ m = inc3 K g at hg
    have h : (z + w) * inc3 K X ^ (n+m) = inc3 K (f*X^m + g*X^n) := by
      rw [add_mul,pow_add,← mul_assoc,← mul_assoc,hf,mul_right_comm w,hg,
        map_add,map_mul,map_mul,map_pow,map_pow]
    have hu : IsUnit (inc K X ^ (n+m)) := IsLocalization.Away.algebraMap_pow_isUnit _ _
    apply hu.mul_left_inj.mp
    rw [eq_shift _ _ _ _ h,ct3_add,shift,shift,map_add,map_mul,map_mul,map_pow,map_pow,
      add_mul,pow_add,← mul_assoc,← mul_assoc,eq_shift K _ _ _ hf,
      mul_right_comm (raw K w),eq_shift K _ _ _ hg]

theorem ct_algebraMap (f : Three K) : ct K (inc3 K f) = inc K (ct3 f) := by
  change raw K (inc3 K f) = _
  simpa only [pow_zero,mul_one] using
    eq_shift K (inc3 K f) 0 f (by rw [pow_zero,mul_one])

theorem ct_shift (z : L3 K) (n : ℕ) (f : Three K)
    (h : z * inc3 K X ^ n = inc3 K f) :
    ct K z * inc K X ^ n = inc K (ct3 f) :=
  eq_shift _ _ _ _ h

theorem ct3_scalar (c : K⟦X⟧) (f : Three K) :
    ct3 (emb K c * f) = c * ct3 f := by
  rw [mul_comm (emb K c),ct3,emb,map_comp,map_comp,RingHom.comp_apply,RingHom.comp_apply,
    Axis.projectAxis_mul,Axis.projectAxis_mul,Axis.projectAxis_mul,mul_comm]
  rfl

theorem ct_scalar (s : L K) (z : L3 K) :
    ct K (extRing K s * z) = s * ct K z := by
  obtain ⟨n,c,hc⟩ := IsLocalization.Away.surj (X : K⟦X⟧) s
  obtain ⟨m,f,hf⟩ := IsLocalization.Away.surj (X : Three K) z
  change s * inc K X ^ n = inc K c at hc
  change z * inc3 K X ^ m = inc3 K f at hf
  have h : extRing K s * z * inc3 K X ^ (n+m) = inc3 K (emb K c * f) := by
    rw [pow_add,mul_mul_mul_comm,hf,← extRing_X,map_mul,← extRing_inc,← hc,map_mul,map_pow]
  apply ((X_unit K).pow (n+m)).mul_left_inj.mp
  rw [ct_shift _ _ _ _ h,ct3_scalar,map_mul,pow_add,mul_mul_mul_comm,hc,
    ct_shift K _ _ _ hf]

end Turns.Reversal.Spatial
