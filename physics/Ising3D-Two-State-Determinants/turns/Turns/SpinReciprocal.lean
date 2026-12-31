import Turns.ReciprocalExact
import Turns.WalkSpinCutoff

/-!
# The reciprocal subfamily of spinor turns

The two conventions satisfy `q u = -U u`. Thus
`b I - c q(u)q(v) + e(q(u) - q(v))` has spinor parameters
`(b, x, y, w) = (b, -e, e, -c)`. The identification includes the
straight and reversal blocks, even before the degree-two reduction.
-/

namespace Turns.Spin

open Reciprocal (Fits)
open Reciprocal.Gauge (full)
open Walk (IsingIdentity Through rule)

/-- All six-by-six blocks agree after the explicit sign change. -/
theorem full_eq_rule (a b c d e : ℂ) :
    full a b c d e = rule (a • (1 : Mat)) (d • (1 : Mat)) (turn b (-e) e (-c)) := by
  funext u v
  rw [full, Reciprocal.Pauli.reciprocal_eq_block, ← rule_eq_block]
  by_cases hv : v = Walk.rev u
  · subst v
    simp
  · simp [rule, hv, Ne.symm hv]

theorem rule_eq_full_of_add_eq_zero (a c b x y w : ℂ) (hxy : x + y = 0) :
    rule (a • (1 : Mat)) (c • (1 : Mat)) (turn b x y w) = full a b (-w) c y := by
  rw [full_eq_rule, neg_neg, eq_neg_of_add_eq_zero_left hxy]

/-- No choice of the complex multiplier gives agreement through degree twelve. -/
theorem no_fit12_of_add_eq_zero (a c b x y w μ : ℂ) (hxy : x + y = 0) :
    ¬ Fits (rule (a • (1 : Mat)) (c • (1 : Mat)) (turn b x y w)) μ 12 := by
  rw [rule_eq_full_of_add_eq_zero a c b x y w hxy]
  exact Reciprocal.no_fit12 a b (-w) c y μ

/-- With multiplier one quarter, degree ten already gives a contradiction. -/
theorem no_quarter_fit10_of_add_eq_zero (a c b x y w : ℂ) (hxy : x + y = 0) :
    ¬ Fits (rule (a • (1 : Mat)) (c • (1 : Mat)) (turn b x y w)) (1/4) 10 := by
  rw [rule_eq_full_of_add_eq_zero a c b x y w hxy]
  exact Reciprocal.no_quarter_fit10 a b (-w) c y

theorem no_identity_of_add_eq_zero (a c b x y w μ : ℂ) (hxy : x + y = 0) :
    ¬ IsingIdentity μ (rule (a • (1 : Mat)) (c • (1 : Mat)) (turn b x y w)) := by
  rw [rule_eq_full_of_add_eq_zero a c b x y w hxy]
  exact Reciprocal.no_identity a b (-w) c y μ

/-- In normalized variables the excluded subfamily is the plane `n = 0`. -/
theorem no_through12_of_n_zero (a m d μ : ℂ) :
    ¬ Through 12 μ (reduced a m 0 d) := by
  have h := no_fit12_of_add_eq_zero a 0 (m+d) 0 0 (d-m) μ (add_zero _)
  rw [zero_smul, rule_eq_block, Reciprocal.fits_iff_moments] at h
  exact h

theorem no_identity_of_n_zero (a m d μ : ℂ) :
    ¬ IsingIdentity μ (reduced a m 0 d) := by
  have h := no_identity_of_add_eq_zero a 0 (m+d) 0 0 (d-m) μ (add_zero _)
  rw [zero_smul, rule_eq_block] at h
  exact h

end Turns.Spin

namespace Turns.Cube

open Walk (IsingIdentity Through rule)

variable {A C : Spin.Mat} {B : Walk.Blocks ℂ} {μ : ℂ}

/-- Every putative spinor identity has a reduced representative with `n ≠ 0`. -/
theorem SpinForm.reduction_nonzero (hf : SpinForm A C B)
    (h : IsingIdentity μ (rule A C B)) :
    ∃ a m n d : ℂ, n ≠ 0 ∧ IsingIdentity μ (Spin.reduced a m n d) := by
  obtain ⟨a, m, n, d, hm⟩ := hf.reduction h
  refine ⟨a, m, n, d, ?_, hm⟩
  intro hn
  subst n
  exact Spin.no_identity_of_n_zero a m d μ hm

/-- Already agreement through degree twelve forces the same restriction. -/
theorem SpinForm.reduction_through_nonzero (hf : SpinForm A C B) {N : ℕ}
    (h : Through N μ (rule A C B)) (hN : 12 ≤ N) :
    ∃ a m n d : ℂ, n ≠ 0 ∧ Through N μ (Spin.reduced a m n d) := by
  obtain ⟨a, m, n, d, hm⟩ := hf.reduction_through h (by omega)
  refine ⟨a, m, n, d, ?_, hm⟩
  intro hn
  subst n
  exact Spin.no_through12_of_n_zero a m d μ (fun k hk hk' => hm k hk (hk'.trans hN))

end Turns.Cube
