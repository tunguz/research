import EvansParameter

/-! A parameter-dependent finite polynomial has a common finite array of
continuous coefficients on the entire frequency interval. A longer array
is allowed, so addition does not require equal degrees. -/
set_option autoImplicit false
noncomputable section
namespace PC3461.Evans.Arb

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def delay (A : Rate → ℕ → E) (s : Rate) : ℕ → E
  | 0 => 0
  | n+1 => A s n

private theorem padded {p : Rate → ℝ → E} (hp : Horizon.PF p) :
    ∃ (m : ℕ) (A : Rate → ℕ → E), (∀ i, Continuous fun s => A s i) ∧
      ∀ n ≥ m, ∀ s, p s = Horizon.poly (fun i : Fin n => A s i.val) := by
  induction hp with
  | const v hv =>
    refine ⟨1, fun s i => if i = 0 then v s else 0, ?_, ?_⟩
    · intro i
      cases i
      · exact hv
      · exact continuous_const
    · rintro (_ | n) hn s
      · omega
      · funext t
        simp [Horizon.poly]
  | @add p q _ _ hp hq =>
    obtain ⟨a,A,ca,ha⟩ := hp
    obtain ⟨b,B,cb,hb⟩ := hq
    refine ⟨max a b, fun s i => A s i + B s i,
      fun i => (ca i).add (cb i), ?_⟩
    intro n hn s
    funext t
    dsimp only
    rw [ha n (le_trans (le_max_left _ _) hn) s, hb n (le_trans (le_max_right _ _) hn) s]
    simp only [Horizon.poly, smul_add, Finset.sum_add_distrib]
  | @shift p _ hp =>
    obtain ⟨a,A,ca,ha⟩ := hp
    refine ⟨a+1, delay A, ?_, ?_⟩
    · intro i
      cases i with
      | zero => exact continuous_const
      | succ n => exact ca n
    · rintro (_ | n) hn s
      · omega
      · funext t
        dsimp only
        rw [ha n (Nat.le_of_succ_le_succ hn) s]
        unfold Horizon.poly
        rw [Fin.sum_univ_succ (n := n)]
        simp only [Fin.val_zero, delay, smul_zero, zero_add, Fin.val_succ,
          pow_succ', mul_smul, Finset.smul_sum]

theorem pf_array {p : Rate → ℝ → E} (hp : Horizon.PF p) :
    ∃ (n : ℕ) (A : Rate → Fin n → E), (∀ i, Continuous fun s => A s i) ∧
      (∀ s, p s = Horizon.poly (A s)) := by
  obtain ⟨m,A,hc,ha⟩ := padded hp
  exact ⟨m, fun s i => A s i.val, fun i => hc i.val, ha m le_rfl⟩

#print axioms pf_array
end PC3461.Evans.Arb
