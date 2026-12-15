import EvansJunction
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-!
# Kerr–AdS₅ normalizable series at conformal infinity

The radial variable is z = 1/y. The unknown is z⁻² (Q, dQ/du). The
constant matrix M₀ is explicit here. The tail H n denotes M_(n+1).
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace PC3461.Evans.Infinity

open Junction
abbrev Amplitude := Ten → ℝ
abbrev Free := Five → ℝ
abbrev Jet := Amplitude × Amplitude
abbrev Tail := ℕ → Jet →L[ℝ] Jet
abbrev Sequence := ℕ → Jet

def M₀ : Jet →ₗ[ℝ] Jet where
  toFun x := ((-2 : ℝ) • x.1 - x.2, 0)
  map_add' a b := by
    refine Prod.ext ?_ (add_zero (0 : Amplitude)).symm
    change (-2 : ℝ) • (a.1 + b.1) - (a.2+b.2) = _
    simp only [Prod.fst_add]
    module
  map_smul' c a := by
    apply Prod.ext
    · change (-2 : ℝ) • (c • a.1) - c • a.2 = c • ((-2 : ℝ) • a.1 - a.2)
      module
    · exact (smul_zero c (A := Amplitude)).symm

theorem indicial (x : Jet) : M₀ (M₀ x) = (-2 : ℝ) • M₀ x := by
  apply Prod.ext
  · exact sub_zero _
  · exact (smul_zero (-2 : ℝ) (A := Amplitude)).symm

theorem kernel_iff (x : Jet) : M₀ x = 0 ↔ x.2 = (-2 : ℝ) • x.1 := by
  change ((-2 : ℝ) • x.1 - x.2, (0 : Amplitude)) = (0, 0) ↔ _
  simp [sub_eq_zero, eq_comm]

def seed (w : ℝ) (a : Free) : Jet := (ttLift w a, (-2 : ℝ) • ttLift w a)

theorem seed_unique (w : ℝ) (a : Free) (x : Jet) :
    (M₀ x = 0 ∧ (tt w).mulVec x.1 = 0 ∧ ∀ i, x.1 (ttFree i) = a i) ↔ x = seed w a := by
  rw [kernel_iff]
  constructor
  · rintro ⟨hx, ho⟩
    have he := (tt_lift_unique w a).unique ho
      (show (tt w).mulVec (ttLift w a) = 0 ∧ ∀ i, ttLift w a (ttFree i) = a i
       from ⟨tt_lift_solves w a, tt_lift_free w a⟩)
    exact Prod.ext he (by rw [hx, he]; rfl)
  · rintro rfl
    exact ⟨rfl, tt_lift_solves _ _, tt_lift_free _ _⟩

def left (n : ℝ) (x : Jet) : Jet := n • x - M₀ x

/-- The coefficient recursion divides by nI − M₀. -/
def solve (n : ℝ) (x : Jet) : Jet := n⁻¹ • (x + (n+2)⁻¹ • M₀ x)

theorem left_solve {n : ℝ} (hn : 0 < n) (x : Jet) : left n (solve n x) = x := by
  have h : n+2 ≠ 0 := by positivity
  rw [left, solve, smul_inv_smul₀ hn.ne', map_smul, map_add, map_smul, indicial]
  apply sub_eq_iff_eq_add.mpr
  rw [add_right_inj, ← smul_right_inj hn.ne', smul_inv_smul₀ hn.ne', smul_comm n,
    ← sub_eq_iff_eq_add, ← smul_sub, ← sub_smul, sub_neg_eq_add, inv_smul_smul₀ h]

theorem solve_left {n : ℝ} (hn : 0 < n) (x : Jet) : solve n (left n x) = x := by
  have hp : n+2 ≠ 0 := by positivity
  rw [solve, left, map_sub, map_smul, indicial, ← sub_smul, sub_neg_eq_add,
    inv_smul_smul₀ hp, sub_add_cancel, inv_smul_smul₀ hn.ne']

def forcing (H : Tail) (n : ℕ) (c : Sequence) : Jet :=
  ∑ i ∈ Finset.range n, H (n - 1 - i) (c i)

/-- Coefficient equations for z V' = (M₀ + z H(z)) V with TT condition. -/
def Formal (w : ℝ) (H : Tail) (c : Sequence) : Prop :=
  M₀ (c 0) = 0 ∧ (tt w).mulVec (c 0).1 = 0 ∧
    ∀ n : ℕ, left ((n:ℝ)+1) (c (n+1)) = forcing H (n+1) c

theorem forcing_agree (H : Tail) {n : ℕ} {a b : Sequence} (h : ∀ i < n, a i = b i) :
    forcing H n a = forcing H n b := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [h i (Finset.mem_range.mp hi)]

def recurse (w : ℝ) (H : Tail) (a : Free) : (n : ℕ) → ((i : ℕ) → i < n → Jet) → Jet
  | 0, _ => seed w a
  | n+1, prev =>
    let c : Sequence := fun i => if h : i < n+1 then prev i h else 0
    solve ((n:ℝ)+1) (forcing H (n+1) c)

def series (w : ℝ) (H : Tail) (a : Free) (n : ℕ) : Jet :=
  Nat.strongRecOn (motive := fun _ => Jet) n (recurse w H a)

theorem start (w : ℝ) (H : Tail) (a : Free) : series w H a 0 = seed w a := by
  rw [series, Nat.strongRecOn_eq, recurse]

theorem series_next (w : ℝ) (H : Tail) (a : Free) (n : ℕ) :
    series w H a (n+1) = solve ((n : ℝ)+1) (forcing H (n+1) (series w H a)) := by
  conv_lhs => rw [series, Nat.strongRecOn_eq, recurse]
  let c : Sequence := fun i => if i < n+1 then series w H a i else 0
  have h : ∀ i < n+1, c i = series w H a i := by
    intro i hi
    simp only [c, ite_eq_left hi]
  change solve ((n:ℝ)+1) (forcing H (n+1) c) = _
  rw [forcing_agree H h]

theorem formal_series (w : ℝ) (H : Tail) (a : Free) : Formal w H (series w H a) := by
  refine ⟨?_, ?_, fun n ↦ ?_⟩
  · rw [start, kernel_iff]; rfl
  · rw [start]; exact tt_lift_solves w a
  · rw [series_next, left_solve (by positivity)]

theorem parameterization (w : ℝ) (H : Tail) (c : Sequence) :
    Formal w H c ↔ ∃! a : Free, c = series w H a := by
  constructor
  · intro hc
    let a : Free := fun i ↦ (c 0).1 (ttFree i)
    refine ⟨a, ?_, ?_⟩
    · funext n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        cases n with
        | zero =>
          rw [start]
          exact (seed_unique w a _).mp ⟨hc.1, hc.2.1, fun _ ↦ rfl⟩
        | succ n =>
          rw [series_next, ← forcing_agree H ih, ← hc.2.2 n, solve_left (by positivity)]
    · intro b hb
      funext i
      dsimp only [a]
      rw [hb, start]
      exact (tt_lift_free w b i).symm
  · rintro ⟨a, rfl, _⟩
    exact formal_series w H a

/-- Sharp 1/n bound on the inverse for the maximum norm on jets. -/
theorem left_bound {n : ℝ} (hn : 0 ≤ n) (x : Jet) : n * ‖x‖ ≤ ‖left n x‖ := by
  have he : left n x = ((n+2) • x.1 + x.2, n • x.2) := by
    apply Prod.ext
    · change n • x.1 - ((-2 : ℝ) • x.1 - x.2) = _
      module
    · exact sub_zero _
  rw [he, Prod.norm_def, Prod.norm_def]
  rcases le_total ‖x.1‖ ‖x.2‖ with h | h
  · rw [max_eq_right h]
    apply le_trans _ (le_max_right _ _)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hn]
  · rw [max_eq_left h]
    apply le_trans _ (le_max_left _ _)
    change n * ‖x.1‖ ≤ ‖(n+2) • x.1 + x.2‖
    have ha := norm_sub_le ((n+2) • x.1 + x.2) x.2
    rw [add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at ha
    linarith [norm_nonneg x.1]

/-- A geometric bound on coefficient matrices gives a geometric bound on jets,
with the same base after absorbing the prefactor. -/
theorem majorant {w K : ℝ} {H : Tail} {c : Sequence}
    (hc : Formal w H c) (hk : 0 ≤ K) (h : ∀ i, ‖H i‖ ≤ K^(i+1)) (n : ℕ) :
    ‖c n‖ ≤ K^n * ‖c 0‖ := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp
    | succ n =>
      have hs : 0 < (n : ℝ)+1 := by positivity
      apply le_of_mul_le_mul_left _ hs
      apply (left_bound hs.le _).trans
      rw [hc.2.2 n, forcing]
      apply (norm_sum_le _ _).trans
      have ht : ∀ i ∈ Finset.range (n+1), ‖H (n+1-1-i) (c i)‖ ≤ K^(n+1) * ‖c 0‖ := by
        intro i hi
        have hi' := Finset.mem_range.mp hi
        calc
          _ ≤ ‖H (n+1-1-i)‖ * ‖c i‖ := (H _).le_opNorm _
          _ ≤ K^(n+1-1-i+1) * (K^i * ‖c 0‖) :=
            mul_le_mul (h _) (ih i hi') (norm_nonneg _) (by positivity)
          _ = _ := by rw [← mul_assoc, ← pow_add, show n+1-1-i+1+i = n+1 by omega]
      simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_succ]
        using Finset.sum_le_sum ht

theorem convergent {w K z : ℝ} {H : Tail} {c : Sequence}
    (hc : Formal w H c) (hk : 0 ≤ K) (h : ∀ i, ‖H i‖ ≤ K^(i+1)) (hz : |z| * K < 1) :
    Summable (fun n ↦ z^n • c n) := by
  apply Summable.of_norm_bounded ((summable_geometric_of_lt_one (by positivity) hz).mul_right ‖c 0‖)
  intro n
  rw [norm_smul, norm_pow, Real.norm_eq_abs, mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (majorant hc hk h n) (by positivity)

#print axioms indicial
#print axioms seed_unique
#print axioms left_solve
#print axioms solve_left
#print axioms formal_series
#print axioms parameterization
#print axioms left_bound
#print axioms majorant
#print axioms convergent
end PC3461.Evans.Infinity
end
