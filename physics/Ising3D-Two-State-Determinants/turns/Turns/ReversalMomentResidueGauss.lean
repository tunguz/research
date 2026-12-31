import Turns.ReversalMomentScale

/-!
# Recovering coefficient bounds from values on the integral ball

By algebraic closure one can choose a point whose distance from each
integral root is one. The same point attains the Gauss norm, as is seen
by multiplying back the linear factors one at a time. This works for
trivial and nondiscrete valuations, with no residue characteristic hypothesis.
-/
noncomputable section
namespace Turns.ReversalMoment
open Reversal.Poles IsUltrametricDist Polynomial

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

private theorem ultra_sub (x y : K) : ‖x-y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa only [sub_eq_add_neg,norm_neg] using norm_add_le_max x (-y)

private theorem far {x y : K} (h : ‖y‖ < ‖x‖) : ‖x‖ ≤ ‖x-y‖ := by
  have h' := norm_add_le_max (x-y) y
  rw [sub_add_cancel] at h'
  exact (le_max_iff.mp h').resolve_right h.not_ge

variable [IsAlgClosed K]

/-- Avoid finitely many prescribed residue classes simultaneously. -/
theorem avoid_integral (s : Finset K) (hs : ∀ a ∈ s, ‖a‖ ≤ 1) :
    ∃ x : integers K, ∀ a ∈ s, 1 ≤ ‖(x:K)-a‖ := by
  classical
  rcases s.eq_empty_or_nonempty with rfl|hne
  · exact ⟨0, by simp⟩
  let P := (∏ a ∈ s, (X-C a)) + 1
  have hd : 0 < P.natDegree := by
    unfold P
    rw [natDegree_add_one,
      natDegree_prod_of_monic _ _ (fun a _ => monic_X_sub_C a)]
    simp [Finset.card_pos.mpr hne]
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root P (natDegree_pos_iff_degree_pos.mp hd).ne'
  have he : ∏ a ∈ s, ‖z-a‖ = 1 := by
    change P.eval z = 0 at hz
    simp only [P,eval_add,eval_prod,eval_sub,eval_X,eval_C,eval_one] at hz
    rw [← norm_prod,eq_neg_of_add_eq_zero_left hz,norm_neg,norm_one]
  have h₁ : ‖z‖ ≤ 1 := by
    by_contra! h
    obtain ⟨a,ha⟩ := hne
    have hall (b : K) (hb : b ∈ s) : 1 < ‖z-b‖ := h.trans_le (far ((hs b hb).trans_lt h))
    rw [← Finset.mul_prod_erase _ _ ha] at he
    have ht : 1 ≤ ∏ b ∈ s.erase a, ‖z-b‖ :=
      Finset.one_le_prod₀ fun b hb => (hall b (Finset.mem_of_mem_erase hb)).le
    exact (hall a ha).not_ge ((le_mul_of_one_le_right (norm_nonneg _) ht).trans he.le)
  refine ⟨⟨z,h₁⟩,fun a ha => ?_⟩
  rw [← Finset.mul_prod_erase _ _ ha] at he
  exact he.ge.trans (mul_le_of_le_one_right (norm_nonneg _)
    (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun b hb =>
      (ultra_sub z b).trans (max_le h₁ (hs b (Finset.mem_of_mem_erase hb)))))

omit [IsAlgClosed K] in
private theorem coeff_linear {x a : K} {g : Polynomial K} (ha : max 1 ‖a‖ ≤ ‖x-a‖)
    (hg : ∀ n, ‖g.coeff n‖ ≤ ‖g.eval x‖) (n : ℕ) :
    ‖((X-C a)*g).coeff n‖ ≤ ‖(((X-C a)*g).eval x)‖ := by
  rw [eval_mul, eval_sub, eval_X, eval_C, norm_mul, sub_mul, coeff_sub, coeff_C_mul]
  refine (ultra_sub _ _).trans (max_le ?_ ?_)
  · apply le_trans _ (le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _ |>.trans ha))
    cases n with
    | zero => rw [coeff_X_mul_zero, norm_zero]; exact norm_nonneg _
    | succ n => rw [coeff_X_mul]; exact hg n
  · rw [norm_mul]
    exact mul_le_mul ((le_max_right _ _).trans ha) (hg n) (norm_nonneg _) (norm_nonneg _)

private theorem coeff_all (f : Polynomial K) (x : K)
    (hx : ∀ a, f.IsRoot a → max 1 ‖a‖ ≤ ‖x-a‖) (n : ℕ) :
    ‖f.coeff n‖ ≤ ‖f.eval x‖ := by
  by_cases h : f.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero h,eval_C,coeff_C]
    split
    · exact le_rfl
    · rw [norm_zero]; exact norm_nonneg _
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_root f
    (natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero h)).ne'
  obtain ⟨g,hg⟩ := dvd_iff_isRoot.mpr ha
  have hg₀ : g ≠ 0 := by
    rintro rfl
    simp [hg] at h
  have hd : g.natDegree < f.natDegree := by
    rw [hg, natDegree_mul (monic_X_sub_C a).ne_zero hg₀, natDegree_X_sub_C]
    omega
  rw [hg]
  refine coeff_linear (hx a ha) (coeff_all g x ?_) n
  intro b hb
  apply hx b
  rw [hg]
  exact dvd_iff_isRoot.mp (dvd_mul_of_dvd_right (dvd_iff_isRoot.mpr hb) _)
termination_by f.natDegree

theorem attain (f : Polynomial K) :
    ∃ x : integers K, ∀ n, ‖f.coeff n‖ ≤ ‖f.eval (x:K)‖ := by
  classical
  by_cases hf : f = 0
  · exact ⟨0, by simp [hf]⟩
  obtain ⟨x,hx⟩ := avoid_integral (f.roots.toFinset.filter (fun a => ‖a‖ ≤ 1))
    (fun _ h => (Finset.mem_filter.mp h).2)
  refine ⟨x,coeff_all f x ?_⟩
  intro a ha
  rcases le_or_gt ‖a‖ 1 with h|h
  · rw [max_eq_left h]
    apply hx
    exact Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots hf).mpr ha),h⟩
  · rw [max_eq_right h.le, norm_sub_rev]
    exact far (lt_of_le_of_lt x.property h)

theorem gauss (f : Polynomial K) (hf : ∀ x : integers K, ‖f.eval (x:K)‖ ≤ 1) (n : ℕ) :
    ‖f.coeff n‖ ≤ 1 := by
  obtain ⟨x,hx⟩ := attain f
  exact (hx n).trans (hf x)

theorem gauss_lt (f : Polynomial K) (hf : ∀ x : integers K, ‖f.eval (x:K)‖ < 1) (n : ℕ) :
    ‖f.coeff n‖ < 1 := by
  obtain ⟨x,hx⟩ := attain f
  exact (hx n).trans_lt (hf x)

/-- Testing nonzero integral arguments suffices. This version is useful
when specializing the Laurent weight marker, whose inverse needs a value. -/
theorem attain_ne (f : Polynomial K) :
    ∃ x : integers K, (x:K) ≠ 0 ∧ ∀ n, ‖f.coeff n‖ ≤ ‖f.eval (x:K)‖ := by
  by_cases hf : f = 0
  · refine ⟨1,one_ne_zero,by simp [hf]⟩
  obtain ⟨x,hx⟩ := attain (X*f)
  have hx' (n : ℕ) : ‖f.coeff n‖ ≤ ‖(x:K)‖ * ‖f.eval (x:K)‖ := by
    simpa only [coeff_X_mul,eval_mul,eval_X,norm_mul] using hx (n+1)
  refine ⟨x,?_,fun n => (hx' n).trans (mul_le_of_le_one_left (norm_nonneg _) x.property)⟩
  intro h
  apply hf
  ext n
  simpa [h] using hx' n

theorem gauss_ne (f : Polynomial K)
    (hf : ∀ x : integers K, (x:K) ≠ 0 → ‖f.eval (x:K)‖ ≤ 1) (n : ℕ) :
    ‖f.coeff n‖ ≤ 1 := by
  obtain ⟨x,h₀,hx⟩ := attain_ne f
  exact (hx n).trans (hf x h₀)

theorem gauss_lt_ne (f : Polynomial K)
    (hf : ∀ x : integers K, (x:K) ≠ 0 → ‖f.eval (x:K)‖ < 1) (n : ℕ) :
    ‖f.coeff n‖ < 1 := by
  obtain ⟨x,h₀,hx⟩ := attain_ne f
  exact (hx n).trans_lt (hf x h₀)

end Turns.ReversalMoment
