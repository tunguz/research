import EvansTransferContinuity

/-!
# One ordinary panel of the Kerr transfer

The coefficient family is the input. Both the exact solution and the
Taylor coefficients are constructed from the existence theorem. Uniqueness
on the panel and through the truncation degree makes the output independent
of those choices.
-/
open Set
open scoped Matrix.Norms.Operator
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace PC3461.Evans.Transfer

abbrev Sq := Matrix (Fin 20) (Fin 20) ℝ

/-- The numerator has n coefficients, the denominator has m+1 (including
the unit constant), and the Taylor polynomial has degree at most d. -/
structure Panel (S : Type) [TopologicalSpace S] where
  n : ℕ
  m : ℕ
  d : ℕ
  a : S → ℕ → Sq
  g : S → ℕ → ℝ
  g0 : ∀ s, g s 0 = 1
  gp : ∀ s, ∀ i ∈ Finset.range m, 0 ≤ g s (i+1)
  ha : ∀ i, Continuous (fun s => a s i)
  hg : ∀ i, Continuous (fun s => g s i)

namespace Panel

variable {S : Type} [TopologicalSpace S]

/-- Exact transfer trajectory normalized at t = 0. -/
def trajectory (p : Panel S) (s : S) : ℝ → Sq :=
  (fundamental p.n p.d (p.a s) (p.g s) (p.g0 s) (p.gp s)).choose

def coeff (p : Panel S) (s : S) : ℕ → Sq :=
  (fundamental p.n p.d (p.a s) (p.g s) (p.g0 s) (p.gp s)).choose_spec.choose

def value (p : Panel S) (s : S) : Sq := p.trajectory s 1

def center (p : Panel S) (s : S) : Sq :=
  ∑ k ∈ Finset.range (p.d+1), p.coeff s k

/-- The integrated residual majorant in the maximum absolute row sum norm. -/
def error (p : Panel S) (s : S) : ℝ :=
  Real.exp (∑ k ∈ Finset.range p.n, ‖p.a s k‖) *
  ∑ k ∈ Finset.Ico p.d (max p.n p.m + p.d + 1),
    ‖residual p.n (p.m+1) p.d (p.a s) (p.g s) (p.coeff s) k‖ / (k+1 : ℝ)

theorem solution (p : Panel S) (s : S) :
    Solution p.n p.m (p.a s) (p.g s) 1 (p.trajectory s) :=
  (fundamental p.n p.d (p.a s) (p.g s) (p.g0 s) (p.gp s)).choose_spec.choose_spec.1

theorem recurrence (p : Panel S) (s : S) :
    p.coeff s 0 = 1 ∧ Recurrence p.n p.m p.d (p.a s) (p.g s) (p.coeff s) := by
  have h := (fundamental p.n p.d (p.a s) (p.g s) (p.g0 s) (p.gp s)).choose_spec.choose_spec.2.2
  exact ⟨h.1, h.2.1⟩

theorem value_eq (p : Panel S) (s : S) {Y : ℝ → Sq}
    (hY : Solution p.n p.m (p.a s) (p.g s) 1 Y) : p.value s = Y 1 :=
  solution_unique (p.g0 s) (p.gp s) (p.solution s) hY (right_mem_Icc.mpr zero_le_one)

theorem center_eq (p : Panel S) (s : S) {c : ℕ → Sq}
    (h0 : c 0 = 1) (hc : Recurrence p.n p.m p.d (p.a s) (p.g s) c) :
    p.center s = ∑ k ∈ Finset.range (p.d+1), c k := by
  apply Finset.sum_congr rfl
  intro k hk
  exact recurrence_unique (p.recurrence s).2 hc ((p.recurrence s).1.trans h0.symm) k
    (Nat.le_of_lt_succ (Finset.mem_range.mp hk))

theorem continuous (p : Panel S) : Continuous p.value :=
  panel_continuous p.ha p.hg p.g0 p.gp continuous_const p.solution

theorem bound (p : Panel S) (s : S) (i j : Fin 20) :
    |p.value s i j - p.center s i j| ≤ p.error s :=
  (fundamental p.n p.d (p.a s) (p.g s) (p.g0 s) (p.gp s)).choose_spec.choose_spec.2.2.2.2 i j

theorem error_nonneg (p : Panel S) (s : S) : 0 ≤ p.error s :=
  (abs_nonneg _).trans (p.bound s 0 0)

#print axioms solution
#print axioms recurrence
#print axioms value_eq
#print axioms center_eq
#print axioms continuous
#print axioms bound
#print axioms error_nonneg

end Panel
end PC3461.Evans.Transfer
