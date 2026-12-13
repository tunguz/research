import DoroPilot.Module

/-!
# Lemma 2.1 (the quadratic identity)

> If `u ∈ E(V)` in an admissible module, then `u(m-1)` is fixed by both `ρ` and `σ`, and
> `u(m-1)² = 0` for every `m ∈ M(G)`.  The quadratic identity also holds for every
> `S`-conjugate of `m`.

Here `E(V) = V^ρ ∩ V^-`.  The proof applies criterion (1) with `m` and with `m⁻¹`.

The last assertion is `quadratic_conj`.  The paper's proof: "conjugating the identity by `S`
preserves the line `ku`".  Each `s ∈ S = ⟨ρ, σ⟩` acts on `u` by a sign
(`act_eq_sign_of_mem_S`), so `u(m^s - 1) = ±u(m - 1)s` (`act_rc_sub`).  Since `u(m - 1)` is
fixed by `ρ` and `σ`, hence by `S`, this is `±u(m - 1)`, and all three conclusions carry
over to `m^s` (`conj_of_fixed`).

The file ends with the preamble of Section 3, which continues Lemma 2.1: an `m ∈ M(G)` of
order prime to three fixes `u`, and so do its `S`-conjugates (`act_eq_self_of_coprime_conj`).
-/

namespace Doro

variable {𝔾 V : Type*} [Group 𝔾] [AddCommGroup V] (R : RightRep 𝔾 V)

/-- `V` has characteristic three (it is an `𝔽₃`-vector space). -/
def Char3 (V : Type*) [AddCommGroup V] : Prop := ∀ x : V, x + x + x = 0

theorem neg_sub_self_of_char3 {V : Type*} [AddCommGroup V] (h3 : Char3 V) (x : V) :
    -x - x = x := by
  calc -x - x = x - (x + x + x) := by abel
    _ = x := by rw [h3, sub_zero]

/-- For `τ = tau ρ n = ρ²nρ²`: `τ² = τ⁻¹ = ρ n⁻¹ ρ` once `τ³ = 1`. -/
theorem tau_sq (F : S3Frame 𝔾) (n : 𝔾) (h : tau F.ρ n * tau F.ρ n * tau F.ρ n = 1) :
    tau F.ρ n * tau F.ρ n = F.ρ * n⁻¹ * F.ρ := by
  rw [eq_inv_of_mul_eq_one_left h]; s3_simp F

theorem RightRep.act_ρρρ (F : S3Frame 𝔾) (x : V) :
    R.act F.ρ (R.act F.ρ (R.act F.ρ x)) = x := by
  rw [← R.act_mul, ← R.act_mul, F.ρρρ', R.act_one]

/-- **Lemma 2.1, main assertion.**  For `u ∈ E(V)` (`uρ = u`, `uσ = -u`) in a module of
characteristic three, admissible over `G`, and `m = g⁻¹g^σ ∈ M(G)`, the vector `u(m - 1)` is
fixed by `ρ`, by `σ` and by `m`.  The last is the quadratic identity `u(m - 1)² = 0`.  The
lemma's last assertion is `quadratic_conj`. -/
theorem quadratic (F : S3Frame 𝔾) (G : Subgroup 𝔾) (hG : IsTriality F G) (h3 : Char3 V)
    (hadm : Admissible R F G) (u : V) (huρ : R.act F.ρ u = u) (huσ : R.act F.σ u = -u)
    {g : 𝔾} (hg : g ∈ G) :
    R.act F.ρ (R.act (tr F.σ g) u - u) = R.act (tr F.σ g) u - u ∧
      R.act F.σ (R.act (tr F.σ g) u - u) = R.act (tr F.σ g) u - u ∧
      R.act (tr F.σ g) (R.act (tr F.σ g) u - u) = R.act (tr F.σ g) u - u := by
  set m := tr F.σ g with hm
  have hcrit := (admissible_iff_opNorm R F G hG).1 hadm
  -- the norm equations for `m` and for `m⁻¹ = tr σ (g^σ)`
  have h1 := hcrit g hg u
  have h2 := hcrit (rc g F.σ) (hG.conj_σ g hg) u
  have c1 := tau_cube F G hG hg
  have c2 := tau_cube F G hG (hG.conj_σ g hg)
  rw [← tr_inv, ← hm] at h2 c2
  have hy : R.act F.σ u - u = u := by rw [huσ]; exact neg_sub_self_of_char3 h3 u
  unfold OpNorm at h1 h2
  rw [hy, tau_sq F _ c1, ← hm] at h1
  rw [hy, tau_sq F _ c2, inv_inv] at h2
  simp only [tau, R.act_mul, huρ] at h1 h2
  set a := R.act m u with ha_def
  set c := R.act m⁻¹ u with hc_def
  -- h1 : u + ρ²(a) + ρ(c) = 0,  h2 : u + ρ²(c) + ρ(a) = 0
  have h1ρ : u + a + R.act F.ρ (R.act F.ρ c) = 0 := by
    have := congrArg (R.act F.ρ) h1
    simpa only [map_add, map_zero, huρ, R.act_ρρρ F] using this
  have haρ : R.act F.ρ a = a := by
    calc R.act F.ρ a = (u + R.act F.ρ (R.act F.ρ c) + R.act F.ρ a) -
          (u + a + R.act F.ρ (R.act F.ρ c)) + a := by abel
      _ = a := by rw [h2, h1ρ]; abel
  have hX : R.act F.ρ (R.act F.ρ c) = -(u + a) := by
    exact eq_neg_of_add_eq_zero_right h1ρ
  have hc : c = -(u + a) := by
    calc c = R.act F.ρ (R.act F.ρ (R.act F.ρ c)) := (R.act_ρρρ F c).symm
      _ = -(u + a) := by rw [hX, map_neg, map_add, huρ, haρ]
  refine ⟨?_, ?_, ?_⟩
  · rw [map_sub, haρ, huρ]
  · -- `aσ = u m σ = u σ m^σ = -u m⁻¹ = -c`
    have hmσ : m * F.σ = F.σ * m⁻¹ := by
      rw [← tr_conj_σ F g, ← hm]; simp only [rc]; group
    have haσ : R.act F.σ a = -c := by
      rw [ha_def, ← R.act_mul, hmσ, R.act_mul, huσ, map_neg]
    rw [map_sub, haσ, huσ, hc]
    calc -(-(u + a)) - -u = a - u + (u + u + u) := by abel
      _ = a - u := by rw [h3, add_zero]
  · have hmc : R.act m c = u := by rw [hc_def, ← R.act_mul, inv_mul_cancel, R.act_one]
    rw [hc, map_neg, map_add] at hmc
    have hma : R.act m a = -u - a := by rw [← hmc]; abel
    rw [map_sub, hma, ← ha_def]
    calc -u - a - a = a - u - (a + a + a) := by abel
      _ = a - u := by rw [h3, sub_zero]

/-! ### `S`-conjugates of `m` -/

/-- A vector fixed by `ρ` and `σ` is fixed by every element of `S = ⟨ρ, σ⟩`. -/
theorem act_eq_self_of_mem_S (F : S3Frame 𝔾) {b : V} (hbρ : R.act F.ρ b = b)
    (hbσ : R.act F.σ b = b) {s : 𝔾} (hs : s ∈ Subgroup.closure {F.ρ, F.σ}) :
    R.act s b = b := by
  induction hs using Subgroup.closure_induction with
  | mem x hx => rcases hx with rfl | rfl <;> assumption
  | one => exact R.act_one b
  | mul x y _ _ hx hy => rw [R.act_mul, hx, hy]
  | inv x _ hx =>
    have h := R.act_inv_act x b
    rwa [hx] at h

/-- Every element of `S = ⟨ρ, σ⟩` acts on `u ∈ E(V)` by a sign. -/
theorem act_eq_sign_of_mem_S (F : S3Frame 𝔾) {u : V} (huρ : R.act F.ρ u = u)
    (huσ : R.act F.σ u = -u) {s : 𝔾} (hs : s ∈ Subgroup.closure {F.ρ, F.σ}) :
    R.act s u = u ∨ R.act s u = -u := by
  induction hs using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact Or.inl huρ
    · exact Or.inr huσ
  | one => exact Or.inl (R.act_one u)
  | mul x y _ _ hx hy =>
    rw [R.act_mul]
    rcases hx with hx | hx <;> rw [hx]
    · exact hy
    · rw [map_neg]
      rcases hy with hy | hy <;> rw [hy]
      · exact Or.inr rfl
      · exact Or.inl (neg_neg u)
  | inv x _ hx =>
    have h := R.act_inv_act x u
    rcases hx with hx | hx <;> rw [hx] at h
    · exact Or.inl h
    · rw [map_neg] at h
      exact Or.inr (neg_eq_iff_eq_neg.mp h)

/-- Each `s ∈ S` maps `u ∈ E(V)` to `±u` (it preserves the line `ku`), so conjugating `m` by
`s` gives `u(m^s - 1) = ±u(m - 1)s`, for any `m`. -/
theorem act_rc_sub (F : S3Frame 𝔾) {u : V} (huρ : R.act F.ρ u = u) (huσ : R.act F.σ u = -u)
    (m : 𝔾) {s : 𝔾} (hs : s ∈ Subgroup.closure {F.ρ, F.σ}) :
    R.act (rc m s) u - u = R.act s (R.act m u - u) ∨
      R.act (rc m s) u - u = -R.act s (R.act m u - u) := by
  have e : R.act (rc m s) u - u = R.act s (R.act m (R.act s⁻¹ u) - R.act s⁻¹ u) := by
    rw [map_sub, R.act_act_inv]; simp only [rc, R.act_mul]
  rcases act_eq_sign_of_mem_S R F huρ huσ (inv_mem hs) with h | h
  · left; rw [e, h]
  · right
    have h' : R.act m (-u) - -u = -(R.act m u - u) := by rw [map_neg]; abel
    rw [e, h, h', map_neg]

/-- If `u ∈ E(V)` and `u(m - 1)` is fixed by `ρ`, `σ` and `m`, the same holds for
`u(m^s - 1)` and `m^s`, for every `s ∈ S`. -/
theorem conj_of_fixed (F : S3Frame 𝔾) {u : V} (huρ : R.act F.ρ u = u)
    (huσ : R.act F.σ u = -u) {m : 𝔾} (hbρ : R.act F.ρ (R.act m u - u) = R.act m u - u)
    (hbσ : R.act F.σ (R.act m u - u) = R.act m u - u)
    (hbm : R.act m (R.act m u - u) = R.act m u - u)
    {s : 𝔾} (hs : s ∈ Subgroup.closure {F.ρ, F.σ}) :
    R.act F.ρ (R.act (rc m s) u - u) = R.act (rc m s) u - u ∧
      R.act F.σ (R.act (rc m s) u - u) = R.act (rc m s) u - u ∧
      R.act (rc m s) (R.act (rc m s) u - u) = R.act (rc m s) u - u := by
  obtain ⟨b, hb⟩ : ∃ b, R.act m u - u = b := ⟨_, rfl⟩
  rw [hb] at hbρ hbσ hbm
  have hbs : ∀ t ∈ Subgroup.closure {F.ρ, F.σ}, R.act t b = b :=
    fun t ht => act_eq_self_of_mem_S R F hbρ hbσ ht
  have hconj : R.act (rc m s) b = b := by
    simp only [rc, R.act_mul]; rw [hbs _ (inv_mem hs), hbm, hbs s hs]
  rcases act_rc_sub R F huρ huσ m hs with hk | hk <;> rw [hb, hbs s hs] at hk <;> rw [hk]
  · exact ⟨hbρ, hbσ, hconj⟩
  · exact ⟨by rw [map_neg, hbρ], by rw [map_neg, hbσ], by rw [map_neg, hconj]⟩

/-- **Lemma 2.1, last assertion.**  The quadratic identity `u(m^s - 1)² = 0` (third conjunct)
holds for every `S`-conjugate `m^s` (`s ∈ S = ⟨ρ, σ⟩`) of `m = g⁻¹g^σ ∈ M(G)`.  The first two
conjuncts, that `u(m^s - 1)` is fixed by `ρ` and `σ`, go beyond the lemma.  They are the fact
the proof of Lemma 4.3 uses ("`v(m^s - 1)` is also `S`-fixed"), and with
`act_eq_self_of_mem_S` they give fixedness by all of `S`.  Here `S` is
`Subgroup.closure {ρ, σ}`, which is the set `S3elts F` of the six words `1, ρ, ρ², σ, ρσ,
ρ²σ` (`coe_closure_eq_S3elts`). -/
theorem quadratic_conj (F : S3Frame 𝔾) (G : Subgroup 𝔾) (hG : IsTriality F G) (h3 : Char3 V)
    (hadm : Admissible R F G) (u : V) (huρ : R.act F.ρ u = u) (huσ : R.act F.σ u = -u)
    {g : 𝔾} (hg : g ∈ G) {s : 𝔾} (hs : s ∈ Subgroup.closure {F.ρ, F.σ}) :
    R.act F.ρ (R.act (rc (tr F.σ g) s) u - u) = R.act (rc (tr F.σ g) s) u - u ∧
      R.act F.σ (R.act (rc (tr F.σ g) s) u - u) = R.act (rc (tr F.σ g) s) u - u ∧
      R.act (rc (tr F.σ g) s) (R.act (rc (tr F.σ g) s) u - u) =
        R.act (rc (tr F.σ g) s) u - u := by
  obtain ⟨h₁, h₂, h₃⟩ := quadratic R F G hG h3 hadm u huρ huσ hg
  exact conj_of_fixed R F huρ huσ h₁ h₂ h₃ hs

/-! ### The preamble of Section 3 -/

/-- If `b = u(m - 1)` is fixed by `m`, then `um^k = u + kb`. -/
theorem act_pow_of_fixed {m : 𝔾} {u : V} (hb : R.act m (R.act m u - u) = R.act m u - u)
    (k : ℕ) : R.act (m ^ k) u = u + k • (R.act m u - u) := by
  induction k with
  | zero => simp [R.act_one]
  | succ k ih =>
    rw [pow_succ, R.act_mul, ih, map_add, map_nsmul, hb, succ_nsmul]
    abel

/-- In characteristic three, if `u(m - 1)² = 0` and `m^r = 1` for some `r` prime to three,
then `um = u`: the polynomials `(X - 1)²` and `X^r - 1` have greatest common divisor
`X - 1`.  Concretely, `um^r = u + r·u(m - 1)`, so `u(m - 1)` is killed by `r` and by `3`. -/
theorem act_eq_self_of_coprime (h3 : Char3 V) {m : 𝔾} {u : V}
    (hb : R.act m (R.act m u - u) = R.act m u - u) {r : ℕ} (hr : ¬ 3 ∣ r) (hmr : m ^ r = 1) :
    R.act m u = u := by
  have h := act_pow_of_fixed R hb r
  rw [hmr, R.act_one] at h
  have hrb : r • (R.act m u - u) = 0 := (add_right_inj u).mp (h.symm.trans (add_zero u).symm)
  have h3b : 3 • (R.act m u - u) = 0 := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, succ_nsmul, two_nsmul]; exact h3 _
  have hgcd : Nat.gcd 3 r = 1 := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 hr
  have hdvd : addOrderOf (R.act m u - u) ∣ Nat.gcd 3 r :=
    Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero h3b) (addOrderOf_dvd_of_nsmul_eq_zero hrb)
  rw [hgcd, Nat.dvd_one, AddMonoid.addOrderOf_eq_one_iff] at hdvd
  exact sub_eq_zero.mp hdvd

/-- **Section 3, preamble.**  For `u ∈ E(V)` in an admissible module of characteristic three,
every `m = g⁻¹g^σ ∈ M(G)` with `m^r = 1` for some `r` prime to three fixes `u`, and so does
every `S`-conjugate `m^s`.  The paper: "For `m` of order prime to `3`, the polynomials
`(X-1)²` and `X^{|m|}-1` have greatest common divisor `X-1`.  Applied to `v` this gives
`vm = v`.  The line spanned by `v` affords the sign character of `S`, so all `S`-translates of
such an `m` fix `v`."  Here `s = 1` gives `um = u`. -/
theorem act_eq_self_of_coprime_conj (F : S3Frame 𝔾) (G : Subgroup 𝔾) (hG : IsTriality F G)
    (h3 : Char3 V) (hadm : Admissible R F G) (u : V) (huρ : R.act F.ρ u = u)
    (huσ : R.act F.σ u = -u) {g : 𝔾} (hg : g ∈ G) {r : ℕ} (hr : ¬ 3 ∣ r)
    (hmr : tr F.σ g ^ r = 1) {s : 𝔾} (hs : s ∈ Subgroup.closure {F.ρ, F.σ}) :
    R.act (rc (tr F.σ g) s) u = u := by
  have hpow : rc (tr F.σ g) s ^ r = 1 := by rw [← rc_pow, hmr]; simp [rc]
  exact act_eq_self_of_coprime R h3 (quadratic_conj R F G hG h3 hadm u huρ huσ hg hs).2.2 hr hpow

end Doro
