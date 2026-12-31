import Magnetization.CertificateGas
import Magnetization.CertificateMobius

/-!
# Outer-circle zero-free disk by vertex deletion

For a finite induced subgraph of maximum degree six, delete a vertex and
rotate the activities at its neighbours one at a time. After deletion each
of those vertices has degree at most five. This degree improvement is what
makes the induction close.
-/

noncomputable section

namespace Magnetization.Certificate.Outer

open Real Finset
variable {V : Type*} [DecidableEq V] {W : ℂ} {s : ℝ}

private lemma update_norm (hw : ‖W‖ = 1) (S : Finset V) (a : V → ℂ) (i : V) :
    ‖update W S a i‖ = ‖a i‖ := by
  by_cases hi : i ∈ S <;> simp [update, hi, hw]

private lemma update_insert (W : ℂ) (S : Finset V) (a : V → ℂ) (i : V) (hi : i ∉ S) :
    update W (insert i S) a = update W {i} (update W S a) := by
  funext j
  by_cases h : j = i
  · subst j
    simp [update, hi]
  · simp [update, h]

/-- Telescope the changes in the partition sum under rotations at a set of sites. -/
private lemma update_many (hw : ‖W‖ = 1) (A j : ℝ) (F : (V → ℂ) → ℂ)
    (S : Finset V) (a : V → ℂ) (ha : ∀ i, ‖a i‖ ≤ A)
    (step : ∀ i ∈ S, ∀ b : V → ℂ, (∀ k, ‖b k‖ ≤ A) →
        ‖F (update W {i} b)‖ ≤ exp j * ‖F b‖) :
    ‖F (update W S a)‖ ≤ exp (S.card * j) * ‖F a‖ := by
  induction S using Finset.induction_on with
  | empty =>
    have hu : update W ∅ a = a := by funext; simp [update]
    simp [hu]
  | @insert i S hi ih =>
    have hsub : ∀ k ∈ S, k ∈ insert i S := fun _ hk ↦ mem_insert_of_mem hk
    rw [update_insert W S a i hi, card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul, add_comm, exp_add, mul_assoc]
    exact (step i (mem_insert_self ..) _ (fun k ↦ (update_norm hw S a k).le.trans (ha k))).trans
      (mul_le_mul_of_nonneg_left (ih (fun k hk ↦ step k (hsub k hk))) (exp_pos _).le)

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- After deleting i, each neighbour j of i loses an edge. -/
private lemma smaller_degree (S : Finset V) (i j : V) (hi : i ∈ S)
    (hj : j ∈ nbr G (S.erase i) i) :
    (nbr G (S.erase i) j).card < (nbr G S j).card := by
  apply card_lt_card
  constructor
  · intro k hk
    exact mem_filter.mpr ⟨mem_of_mem_erase (mem_filter.mp hk).1, (mem_filter.mp hk).2⟩
  · intro h
    have hep : G.Adj i j := (mem_filter.mp hj).2
    have hk := h (mem_filter.mpr ⟨hi, hep.symm⟩ : i ∈ nbr G S j)
    exact notMem_erase i S (mem_filter.mp hk).1

private lemma one_site (hs : 0 < s) (hw : ‖W‖ = 1) (hd : ‖1-W‖ = 2*s)
    {B C a : ℂ} {k : ℕ} (hk : k ≤ 6) (hb : B ≠ 0)
    (ha : ‖a‖ ≤ exp (-L s)) (hc : ‖C‖ ≤ exp (k * J s) * ‖B‖) :
    B + a*C ≠ 0 ∧ (k ≤ 5 → ‖B + W*a*C‖ ≤ exp (J s) * ‖B + a*C‖) := by
  have hj := J_pos hs
  have he : L s = T s + 5 * J s := rfl
  have hρ : ‖a*C/B‖ ≤ exp (-L s + k*J s) := by
    rw [norm_div, norm_mul, exp_add, div_le_iff₀ (norm_pos_iff.mpr hb), mul_assoc]
    exact mul_le_mul ha hc (norm_nonneg _) (exp_pos _).le
  have h₀ : ‖a*C/B‖ < 1 := by
    apply hρ.trans_lt
    rw [exp_lt_one_iff, he]
    have hk' : (k : ℝ) ≤ 6 := by exact_mod_cast hk
    nlinarith [J_lt_T hs]
  have hne : B + a*C ≠ 0 := by
    intro h
    have hx : a*C/B = -1 := (div_eq_iff hb).mpr (by linear_combination h)
    rw [hx, norm_neg, norm_one] at h₀
    exact lt_irrefl _ h₀
  refine ⟨hne, fun hk₅ ↦ ?_⟩
  have h₅ : ‖a*C/B‖ ≤ exp (-T s) := by
    apply hρ.trans
    rw [exp_le_exp, he]
    have hk' : (k : ℝ) ≤ 5 := by exact_mod_cast hk₅
    nlinarith
  rw [← div_le_iff₀ (norm_pos_iff.mpr hne), ← norm_div]
  have hid : (B + W*a*C)/(B + a*C) = (1 + W * (a*C/B))/(1 + a*C/B) := by
    rw [← mul_div_assoc, one_add_div hb, one_add_div hb, ← mul_assoc, div_div_div_cancel_right₀ hb]
  rw [hid]
  exact mobius_bound hs hw hd h₅

private lemma rotated_insert (W : ℂ) (S : Finset V) (i : V) (a : V → ℂ) (hi : i ∉ S) :
    Z G W (insert i S) (update W {i} a) =
      Z G W S a + W * a i * Z G W S (update W (nbr G S i) a) := by
  have he : Set.EqOn (update W {i} a) a ↑S := by
    intro j hj
    have hn : j ≠ i := fun h ↦ hi (h ▸ hj)
    simp [update, hn]
  have he' : Set.EqOn (update W (nbr G S i) (update W {i} a)) (update W (nbr G S i) a) ↑S := by
    intro j hj
    have hn : j ≠ i := fun h ↦ hi (h ▸ hj)
    simp [update, hn]
  rw [Z_insert G W S i _ hi, Z_congr G W S he, Z_congr G W S he']
  simp [update]

/-- The interaction is a unit complex number. With the stated smallness of
the activities, the partition function is nonzero and a rotation at a site
of degree at most five costs at most exp J in modulus. -/
theorem gas_zero_free (hs : 0 < s) (hw : ‖W‖ = 1) (hd : ‖1-W‖ = 2*s)
    (S : Finset V) (hdeg : ∀ i ∈ S, (nbr G S i).card ≤ 6)
    (a : V → ℂ) (ha : ∀ i, ‖a i‖ ≤ exp (-L s)) :
    Z G W S a ≠ 0 ∧ ∀ i ∈ S, (nbr G S i).card ≤ 5 →
      ‖Z G W S (update W {i} a)‖ ≤ exp (J s) * ‖Z G W S a‖ := by
  induction S using Finset.strongInductionOn generalizing a with
  | _ S ih =>
    have claim (i : V) (hi : i ∈ S) : Z G W S a ≠ 0 ∧ ((nbr G S i).card ≤ 5 →
        ‖Z G W S (update W {i} a)‖ ≤ exp (J s) * ‖Z G W S a‖) := by
      have hdeg' (j : V) (hj : j ∈ S.erase i) : (nbr G (S.erase i) j).card ≤ 6 := by
        apply le_trans _ (hdeg j (mem_of_mem_erase hj))
        exact card_le_card (filter_subset_filter _ (erase_subset _ _))
      have hind := ih (S.erase i) (erase_ssubset hi) hdeg'
      let R := nbr G (S.erase i) i
      have hsub : R ⊆ nbr G S i := filter_subset_filter _ (erase_subset _ _)
      have hstep (j : V) (hj : j ∈ R) (b : V → ℂ) (hb : ∀ k, ‖b k‖ ≤ exp (-L s)) :
          ‖Z G W (S.erase i) (update W {j} b)‖ ≤ exp (J s) * ‖Z G W (S.erase i) b‖ := by
        have hj' : j ∈ S.erase i := (mem_filter.mp hj).1
        apply (hind b hb).2 j hj'
        have hlt := smaller_degree G S i j hi hj
        have hle := hdeg j (mem_of_mem_erase hj')
        omega
      have hc := update_many hw (exp (-L s)) (J s) (Z G W (S.erase i)) R a ha hstep
      have hk := card_le_card hsub
      have hsite := one_site hs hw hd (hk.trans (hdeg i hi)) (hind a ha).1 (ha i) hc
      have he := Z_insert G W (S.erase i) i a (notMem_erase i S)
      have he' := rotated_insert G W (S.erase i) i a (notMem_erase i S)
      rw [insert_erase hi] at he he'
      rw [he, he']
      exact ⟨hsite.1, fun h ↦ hsite.2 (hk.trans h)⟩
    refine ⟨?_, fun i hi ↦ (claim i hi).2⟩
    rcases S.eq_empty_or_nonempty with h | ⟨i, hi⟩
    · simp [h]
    · exact (claim i hi).1

end Magnetization.Certificate.Outer
