import Comparison

/- A contraction on fields over any set. Uniform geometric convergence
lets us keep both holomorphicity and reality, including at the axis. -/
open Set Metric Filter Topology
set_option autoImplicit false
noncomputable section
namespace PC3461.AdSPicard
variable {X E : Type*} [NormedAddCommGroup E] [CompleteSpace E]

theorem fixed {s : Set X} {P : (X → E) → Prop} {T : (X → E) → X → E}
    {u : X → E} {R : ℝ} (hr : 0 < R) (start : P u)
    (step : ∀ f, P f → P (T f))
    (first : ∀ x ∈ s, dist (u x) (T u x) ≤ R)
    (con : ∀ f g, P f → P g → ∀ M : ℝ, 0 ≤ M →
      (∀ x ∈ s, dist (f x) (g x) ≤ M) →
      ∀ x ∈ s, dist (T f x) (T g x) ≤ M/2)
    (closed : ∀ (U : ℕ → X → E) (f : X → E), (∀ n, P (U n)) →
      TendstoUniformlyOn U f atTop s → P f) :
    ∃ f : X → E, P f ∧ EqOn f (T f) s ∧
      ∀ n : ℕ, ∀ x ∈ s, dist (T^[n] u x) (f x) ≤ 2*R*(1/2)^n := by
  let U : ℕ → X → E := fun n => T^[n] u
  have recU (n : ℕ) : U (n+1) = T (U n) := Function.iterate_succ_apply' T n u
  have good (n : ℕ) : P (U n) := by
    induction n with
    | zero => exact start
    | succ n ih => rw [recU]; exact step _ ih
  have est (n : ℕ) : ∀ x ∈ s, dist (U n x) (U (n+1) x) ≤ R*(1/2)^n := by
    induction n with
    | zero => simpa [U] using first
    | succ n ih =>
      rw [recU n,recU (n+1),pow_succ,← mul_assoc, mul_one_div]
      exact con _ _ (good n) (good (n+1)) _ (by positivity) ih
  have lim (x : X) : ∃ v, x ∈ s → Tendsto (fun n => U n x) atTop (𝓝 v) := by
    by_cases hx : x ∈ s
    · obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete
        (cauchySeq_of_le_geometric (1/2) R (by norm_num) (fun n => est n x hx))
      exact ⟨v,fun _ => hv⟩
    · exact ⟨0,fun h => (hx h).elim⟩
  choose f hf using lim
  have err (n : ℕ) (x : X) (hx : x ∈ s) : dist (U n x) (f x) ≤ 2*R*(1/2)^n := by
    have he (m : ℕ) : dist (U (m+n) x) (U (m+1+n) x) ≤ R*(1/2)^n * (1/2)^m := by
      rw [show m+1+n = m+n+1 by omega, mul_assoc, ← pow_add, Nat.add_comm n]
      exact est _ x hx
    have e := dist_le_of_le_geometric_of_tendsto₀ (1/2) (R*(1/2)^n)
      (f := fun m => U (m+n) x) (by norm_num) he ((hf x hx).comp (tendsto_add_atTop_nat n))
    rw [Nat.zero_add] at e
    exact e.trans (le_of_eq (by ring))
  have decay : Tendsto (fun n : ℕ => 2*R*(1/2)^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ))
      (by norm_num) (by norm_num)).const_mul (2*R)
  have uniform : TendstoUniformlyOn U f atTop s := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [decay.eventually (gt_mem_nhds hε)] with n hn x hx
    rw [dist_comm]
    exact (err n x hx).trans_lt hn
  have pf := closed U f good uniform
  refine ⟨f,pf,?_,err⟩
  intro x hx
  have bnd (n : ℕ) : dist (U (n+1) x) (T f x) ≤ 2*R*(1/2)^n /2 := by
    rw [recU]
    exact con _ _ (good n) pf _ (by positivity) (err n) x hx
  have zero : Tendsto (fun n : ℕ => 2*R*(1/2)^n /2) atTop (𝓝 0) := by
    simpa using decay.div_const 2
  have eq : Tendsto (fun n : ℕ => U (n+1) x) atTop (𝓝 (T f x)) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) bnd zero)
  exact tendsto_nhds_unique ((hf x hx).comp (tendsto_add_atTop_nat 1)) eq

#print axioms fixed
end PC3461.AdSPicard
end
