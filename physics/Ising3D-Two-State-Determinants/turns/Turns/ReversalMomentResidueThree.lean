import Turns.ReversalMomentResidueLow

/-!
# Eliminating the scaled p and e residues by three moments

All three equations refer to the same Frobenius power. No coefficient
of the common prefactor is divided out, including when the degree N
constant term or the third inverse-square-root coefficient vanishes.
-/
noncomputable section
namespace Turns.LastPole
open scoped PowerSeries
open PowerSeries
variable {K : Type*} [Field K] [CharP K 3]

theorem three_index (t : ℕ) (ht : 0 < t) : ∃ a : ℕ, 3^t = 3 + 2*a := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases hz : t = 0
    · exact ⟨0, by simp [hz]⟩
    obtain ⟨a,ha⟩ := ih (by omega)
    exact ⟨3+3*a, by rw [pow_succ, ha]; ring⟩

omit [CharP K 3] in
theorem psi_factor (e b γ : K) (G : (Phase K)⟦X⟧)
    (hG : F e b γ * G^2 = 1) (t a : ℕ) (ha : 3^t = 3 + 2*a) :
    psi e b γ G = H e b γ a * G^(3^t) := by
  have h₁ : F e b γ ^ a * G^(3^t) = G^3 := by
    rw [ha, pow_add, pow_mul, mul_left_comm, ← mul_pow, hG, one_pow, mul_one]
  rw [H, mul_assoc, h₁]
  rfl

/-- Exact constant-term decomposition. Only the two orders N and 2N of
the prefactor contribute. The phase edge contribution occurs at 2N. -/
theorem decompose (e b γ : K) (G : (Phase K)⟦X⟧)
    (hG : F e b γ * G^2 = 1) (t a : ℕ) (ha : 3^t = 3 + 2*a) (ℓ : ℕ) (hl : 1 ≤ ℓ) :
    ct (psi e b γ G) (2*ℓ*(3^t)) =
      ct (H e b γ a) (3^t) * (ct G (2*ℓ-1))^(3^t) +
      (ct (H e b γ a) (2*3^t) * (ct G (2*ℓ-2))^(3^t) +
        2*e^3*(2*e^2)^a * (side (coeff (2*ℓ-2) G))^(3^t)) := by
  have hp := shape_H e b γ a
  rw [← ha] at hp
  have h₀ : coeff 0 (H e b γ a) = 0 := by
    simp [H, V, coeff_zero_eq_constantCoeff]
  have hu (i : ℕ) (hi : i ≥ 3*3^t) := hp.height i (by omega)
  have h₁ (j : ℤ) (hj : 3^t ≤ j.natAbs) : (coeff (3^t) (H e b γ a)).coeff j = 0 := by
    rcases hj.eq_or_lt with h | h
    · rw [hp.edge _ _ (by omega) h.symm, ite_eq_right (by omega)]
    exact hp.width _ _ h
  have h₂ (j : ℤ) (hj : j.natAbs = 3^t) :
      (coeff (2*3^t) (H e b γ a)).coeff j = 2*e^3*(2*e^2)^a := by
    rw [hp.edge _ _ le_rfl hj, ite_eq_left rfl]
  unfold ct
  rw [psi_factor e b γ G hG t a ha, selected_terms _ _ _ _ (by omega) hu h₀,
    AddMonoidAlgebra.coeff_add, Finsupp.add_apply, product_ct_small _ _ _ h₁,
    product_ct _ _ _ _ (hp.width _) h₂]

theorem three_zero (e p b γ : K) (G : (Phase K)⟦X⟧)
    (hG : F e b γ * G^2 = 1) (hG0 : constantCoeff G = 1) (t : ℕ) (ht : 0 < t)
    (hm : ∀ ℓ : ℕ, ℓ = 1 ∨ ℓ = 2 ∨ ℓ = 5 → ct (psi e b γ G) (2*ℓ*(3^t)) = 0)
    (hp : 2*p + 4*e = 0) : e = 0 ∧ p = 0 := by
  obtain ⟨a,ha⟩ := three_index t ht
  obtain ⟨s0,s1,t0,t2,s9,t8⟩ := lowCoeffs e b γ G hG hG0
  let L := ct (H e b γ a) (3^t)
  let R := 2*e^3*(2*e^2)^a
  have hn : (3:ℕ)^t ≠ 0 := by positivity
  have h₁ := hm 1 (by decide)
  have h₂ := hm 2 (by decide)
  have h₅ := hm 5 (by decide)
  rw [decompose e b γ G hG t a ha 1 (by decide)] at h₁
  rw [decompose e b γ G hG t a ha 2 (by decide)] at h₂
  rw [decompose e b γ G hG t a ha 5 (by decide)] at h₅
  have hk : ct (H e b γ a) (2*3^t) = 0 := by
    rw [show 2*1-1 = 1 by decide, show 2*1-2 = 0 by decide, s0, s1,t0,
      zero_pow hn, mul_zero, mul_zero, one_pow, mul_one, zero_add, add_zero] at h₁
    exact h₁
  have ha' : L * ct G 3 ^ (3^t) + R * e^(3^t) = 0 := by
    rw [hk, zero_mul, zero_add, show 2*2-2 = 2 by decide, t2] at h₂
    exact h₂
  have hb : L * (ct G 3 ^ (3^t)) ^ 3 = 0 := by
    rw [hk, zero_mul, zero_add, show 2*5-1 = 9 by decide,
      show 2*5-2 = 8 by decide, t8, s9, add_pow_char_pow, mul_pow, mul_pow e, pow_right_comm] at h₅
    change L * ((ct G 3 ^ (3^t)) ^ 3 + (ct G 3)^(3^t) * ((ct G 2)^3)^(3^t)) +
      R * (e^(3^t) * ((ct G 2)^3)^(3^t)) = 0 at h₅
    linear_combination h₅ - ((ct G 2)^3)^(3^t) * ha'
  have hs : L * (ct G 3 ^ (3^t)) = 0 := by
    rcases mul_eq_zero.mp hb with h | h
    · rw [h, zero_mul]
    have hz : ct G 3 ^ (3^t) = 0 := by by_contra hh; exact (pow_ne_zero 3 hh) h
    rw [hz, mul_zero]
  rw [hs, zero_add] at ha'
  have htwo : (2:K) ≠ 0 := by
    change (↑(2:ℕ) : K) ≠ 0
    rw [Ne, CharP.cast_eq_zero_iff K 3]
    decide
  have he : e = 0 := by
    by_contra h
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero htwo (pow_ne_zero _ h))
      (pow_ne_zero _ (mul_ne_zero htwo (pow_ne_zero _ h)))) (pow_ne_zero _ h)) ha'
  rw [he, mul_zero, add_zero] at hp
  exact ⟨he, (mul_eq_zero.mp hp).resolve_left htwo⟩

end Turns.LastPole
