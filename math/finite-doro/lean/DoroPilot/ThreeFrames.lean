import DoroPilot.CoreTransfer

/-!
# Lemma 4.4 (three frames), first assertion

> Suppose `χ : G ↠ (k,+)` satisfies `χ(h^ρ) = χ(h)` and `χ(h^σ) = -χ(h)`.  Put `M = ker χ`.
> There is a `g ∈ M(G)` of `3`-power order with `χ(g) = 1`.

The paper's proof:

> If `χ(h) = 1`, then `m = h⁻¹h^σ` satisfies `χ(m) = -2 = 1`.  Powers of `m` belong to
> `M(G)` since `[(m^ρ)^n, σ] = m^n` by commutation and the triality norm.  Choose a power
> which retains the `3`-part and kills the prime-to-three part of `m`.

We formalize this with `χ` a function `𝔾 → ZMod 3` that is additive on `G`.  The proof
uses only the `σ`-sign of `χ`, not its `ρ`-invariance.  We take the power `m^{r²}`, where `r`
is the prime-to-three part of the order of `m`: then `r² ≡ 1 (mod 3)`, so `χ(m^{r²}) = 1`.
-/

namespace Doro

variable {𝔾 : Type*} [Group 𝔾]

variable (F : S3Frame 𝔾) (G : Subgroup 𝔾) (hG : IsTriality F G)
include hG

/-- Powers of translations are translations: `m^n = [(m^ρ)^n, σ]`. -/
theorem tr_pow {u : 𝔾} (hu : u ∈ G) (n : ℕ) :
    tr F.σ (rc (tr F.σ u) F.ρ ^ n) = tr F.σ u ^ n := by
  have hab := (translations_commute F G hG hu).1
  have hrev := rev_norm F G hG hu
  have hσa := tr_rc_ρ_σ F u
  set m := tr F.σ u
  set a := rc m F.ρ
  set b := rc m (F.ρ * F.ρ)
  have hba : b * a = m⁻¹ := by
    rw [mul_assoc] at hrev; exact eq_inv_of_mul_eq_one_right hrev
  have hcomm : Commute b a := hab.symm
  show (a ^ n)⁻¹ * rc (a ^ n) F.σ = m ^ n
  rw [rc_pow, hσa]
  calc (a ^ n)⁻¹ * b⁻¹ ^ n = (b ^ n * a ^ n)⁻¹ := by rw [mul_inv_rev, inv_pow]
    _ = ((b * a) ^ n)⁻¹ := by rw [hcomm.mul_pow]
    _ = m ^ n := by rw [hba, inv_pow, inv_inv]

/-- **Lemma 4.4, first assertion.**  If `χ : G → ZMod 3` is additive, onto, and negated by
`σ`, then some translation `g = [x, σ] ∈ M(G)` has `3`-power order and `χ(g) = 1`. -/
theorem exists_threePower_transl (hfin : ∀ g ∈ G, IsOfFinOrder g) (χ : 𝔾 → ZMod 3)
    (hχ : ∀ a ∈ G, ∀ b ∈ G, χ (a * b) = χ a + χ b) (hχσ : ∀ h ∈ G, χ (rc h F.σ) = -χ h)
    (hsurj : ∃ h ∈ G, χ h = 1) :
    ∃ x ∈ G, χ (tr F.σ x) = 1 ∧ ∃ a : ℕ, tr F.σ x ^ (3 ^ a) = 1 := by
  obtain ⟨h, hh, hχh⟩ := hsurj
  have hχ1 : χ 1 = 0 := by
    have := hχ 1 G.one_mem 1 G.one_mem
    rw [one_mul] at this
    linear_combination -this
  have hχinv : ∀ x ∈ G, χ x⁻¹ = -χ x := fun x hx => by
    have := hχ x hx x⁻¹ (G.inv_mem hx)
    rw [mul_inv_cancel, hχ1] at this
    linear_combination -this
  have hmG : tr F.σ h ∈ G := G.mul_mem (G.inv_mem hh) (hG.conj_σ h hh)
  -- `χ(m) = -2 = 1`
  have hχm : χ (tr F.σ h) = 1 := by
    show χ (h⁻¹ * rc h F.σ) = 1
    rw [hχ _ (G.inv_mem hh) _ (hG.conj_σ h hh), hχinv h hh, hχσ h hh, hχh]
    decide
  have hχpow : ∀ n : ℕ, χ (tr F.σ h ^ n) = n * χ (tr F.σ h) := by
    intro n
    induction n with
    | zero => simp [hχ1]
    | succ n ih =>
      rw [pow_succ, hχ _ (G.pow_mem hmG n) _ hmG, ih]
      push_cast; ring
  -- the prime-to-three part `r` of the order of `m`
  have hN : orderOf (tr F.σ h) ≠ 0 := (hfin _ hmG).orderOf_pos.ne'
  obtain ⟨r, hr_def⟩ : ∃ r, r = ordCompl[3] (orderOf (tr F.σ h)) := ⟨_, rfl⟩
  have hr : ¬ 3 ∣ r := hr_def ▸ Nat.not_dvd_ordCompl Nat.prime_three hN
  have hr3 : (r : ZMod 3) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  have hsplit := Nat.ordProj_mul_ordCompl_eq_self (orderOf (tr F.σ h)) 3
  rw [← hr_def] at hsplit
  refine ⟨rc (tr F.σ h) F.ρ ^ (r * r), G.pow_mem (hG.conj_ρ _ hmG) _, ?_,
    (orderOf (tr F.σ h)).factorization 3, ?_⟩
  · rw [tr_pow F G hG hh, hχpow, hχm, mul_one]
    push_cast
    have key : ∀ z : ZMod 3, z ≠ 0 → z * z = 1 := by decide
    exact key _ hr3
  · rw [tr_pow F G hG hh, ← pow_mul]
    have e : r * r * 3 ^ (orderOf (tr F.σ h)).factorization 3 = orderOf (tr F.σ h) * r := by
      calc r * r * 3 ^ (orderOf (tr F.σ h)).factorization 3
          = (3 ^ (orderOf (tr F.σ h)).factorization 3 * r) * r := by ring
        _ = orderOf (tr F.σ h) * r := by rw [hsplit]
    rw [e, pow_mul, pow_orderOf_eq_one, one_pow]

end Doro
