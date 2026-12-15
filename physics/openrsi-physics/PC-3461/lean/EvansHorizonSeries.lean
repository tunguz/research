import EvansHorizonJet

/-! Formal recursion at the irregular end. H i represents M_(i+2).
The formal series need not converge. This file does not identify it with
an actual solution of the differential system. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace PC3461.Evans.Horizon

abbrev Tail := ℕ → Jet →ₗ[ℝ] Jet
abbrev Sequence := ℕ → Jet

/-- Contributions of coefficients M₂ and higher to degree n+1. -/
def older (H : Tail) (n : ℕ) (c : Sequence) : Jet :=
  ∑ i ∈ Finset.range n, H (n - 1 - i) (c i)

def forcing (k : ℝ) (H : Tail) (n : ℕ) (c : Sequence) : Jet :=
  M₁ k (c n) - (n : ℝ) • c n + older H n c

/-- Coefficient equations for y²V' = (-K + yM₁ + y²H(y))V. -/
def Formal (k : ℝ) (H : Tail) (c : Sequence) : Prop :=
  K k (c 0) = 0 ∧ ∀ n, K k (c (n + 1)) = forcing k H n c

def nextJet (k : ℝ) (n : ℕ) (F R : Jet) : Jet :=
  W k F + ((n : ℝ) + 1)⁻¹ • P (M₁ k (W k F) + R)

theorem solve_step {k : ℝ} (hk : k ≠ 0) (n : ℕ) (F R : Jet) (hF : P F = 0) :
    K k (nextJet k n F R) = F := by
  rw [nextJet, map_add, map_smul, K_P, smul_zero, add_zero, K_W hk, hF, sub_zero]

theorem solvable_next (k : ℝ) (n : ℕ) (F R : Jet) :
    P (M₁ k (nextJet k n F R) - ((n : ℝ) + 1) • nextJet k n F R + R) = 0 := by
  have hp : (n : ℝ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero _
  rw [nextJet, map_add (M₁ k), map_smul (M₁ k)]
  generalize h : M₁ k (W k F) + R = Z₁
  rw [map_add, map_sub, map_add, map_smul, P_M_P, smul_zero, add_zero,
    map_smul, map_add, P_W, zero_add, map_smul, P_sq, smul_inv_smul₀ hp]
  rw [← h, map_add]
  module

theorem older_agree (H : Tail) {n : ℕ} {a b : Sequence} (h : ∀ i < n, a i = b i) :
    older H n a = older H n b := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [h i (Finset.mem_range.mp hi)]

theorem forcing_agree (k : ℝ) (H : Tail) {n : ℕ} {a b : Sequence}
    (h : ∀ i ≤ n, a i = b i) : forcing k H n a = forcing k H n b := by
  rw [forcing, forcing, h n le_rfl, older_agree H (fun i hi => h i hi.le)]

/-- The value at n+1 reads only entries through n of the earlier sequence. -/
def recurse (k : ℝ) (H : Tail) (v : Five) : (n : ℕ) → ((i : ℕ) → i < n → Jet) → Jet
  | 0, _ => seed v
  | n+1, prev =>
    let c : Sequence := fun i => if h : i < n+1 then prev i h else 0
    nextJet k n (forcing k H n c) (older H (n+1) c)

def series (k : ℝ) (H : Tail) (v : Five) (n : ℕ) : Jet :=
  Nat.strongRecOn (motive := fun _ => Jet) n (recurse k H v)

theorem start (k : ℝ) (H : Tail) (v : Five) : series k H v 0 = seed v := by
  rw [series, Nat.strongRecOn_eq, recurse]

theorem series_next (k : ℝ) (H : Tail) (v : Five) (n : ℕ) :
    series k H v (n+1) =
      nextJet k n (forcing k H n (series k H v)) (older H (n+1) (series k H v)) := by
  conv_lhs => rw [series, Nat.strongRecOn_eq, recurse]
  let c : Sequence := fun i => if i < n+1 then series k H v i else 0
  have h : ∀ i < n+1, c i = series k H v i := by
    intro i hi
    simp only [c, ite_eq_left hi]
  change nextJet k n (forcing k H n c) (older H (n+1) c) = _
  rw [forcing_agree k H (fun i hi => h i (Nat.lt_succ_of_le hi)), older_agree H h]

theorem compatible (k : ℝ) (H : Tail) (v : Five) (n : ℕ) :
    P (forcing k H n (series k H v)) = 0 := by
  cases n with
  | zero => simp [forcing, older, start, resonance]
  | succ n =>
    rw [forcing, series_next, Nat.cast_succ]
    exact solvable_next k n _ _

theorem formal_series {k : ℝ} (hk : k ≠ 0) (H : Tail) (v : Five) :
    Formal k H (series k H v) := by
  constructor
  · rw [start, ← P_seed v, K_P]
  · intro n
    rw [series_next]
    exact solve_step hk _ _ _ (compatible k H v n)

theorem regular_series {k : ℝ} (hk : k ≠ 0) {H : Tail} {c : Sequence}
    (hc : Formal k H c) :
    (c 0).1 0 = 0 ∧ (c 0).1 1 = 0 ∧ (c 0).1 2 = 0 ∧ (c 0).1 3 = 0 ∧ (c 1).1 0 = 0 := by
  apply cancellation hk hc.1
  simpa [forcing, older] using hc.2 0

/-- Each step is forced by its equation and the solvability of the next. -/
theorem determined {k : ℝ} (hk : k ≠ 0) (n : ℕ) (F R u : Jet) (he : K k u = F)
    (hs : P (M₁ k u - ((n : ℝ) + 1) • u + R) = 0) : u = nextJet k n F R := by
  have hp : (n : ℝ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero _
  rw [map_add, map_sub, map_smul] at hs
  have h : P (M₁ k u) + P R = ((n : ℝ) + 1) • P u := by
    rw [← sub_eq_zero]
    rw [← hs]
    module
  rw [nextJet, ← he, W_K hk, map_sub (M₁ k), map_add, map_sub, P_M_P, sub_zero,
    h, inv_smul_smul₀ hp, sub_add_cancel]

theorem determined_next {k : ℝ} (hk : k ≠ 0) {H : Tail} {c : Sequence}
    (hc : Formal k H c) (n : ℕ) :
    c (n+1) = nextJet k n (forcing k H n c) (older H (n+1) c) := by
  apply determined hk n _ _ _ (hc.2 n)
  rw [← Nat.cast_succ, ← forcing, ← hc.2, P_K]

theorem formal_unique {k : ℝ} (hk : k ≠ 0) {H : Tail} {c d : Sequence}
    (hc : Formal k H c) (hd : Formal k H d) (h : c 0 = d 0) : c = d := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact h
    | succ n =>
      rw [determined_next hk hc, determined_next hk hd, older_agree H ih,
        forcing_agree k H (fun i hi => ih i (Nat.lt_succ_of_le hi))]

/-- The full formal solution space is parameterized by five independent reals. -/
theorem parameterization {k : ℝ} (hk : k ≠ 0) (H : Tail) (c : Sequence) :
    Formal k H c ↔ ∃! v : Five, c = series k H v := by
  constructor
  · intro hc
    have h0 : L (c 0) = c 0 := by
      have h := hc.1
      change k • (c 0 - L (c 0)) = 0 at h
      exact (sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_left hk)).symm
    obtain ⟨v,hv,hu⟩ := (kernel_iff (c 0)).mp h0
    refine ⟨v, formal_unique hk hc (formal_series hk H v) (hv.trans (start k H v).symm), ?_⟩
    intro w hw
    exact hu w (by rw [hw, start])
  · rintro ⟨v,rfl,_⟩
    exact formal_series hk H v

#print axioms solve_step
#print axioms formal_series
#print axioms regular_series
#print axioms formal_unique
#print axioms parameterization

end PC3461.Evans.Horizon
