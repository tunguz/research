import Turns.WalkSpinIdentity

/-!
# Finite pressure cutoffs

The conditional spinor exclusions use agreement only through the specified
order. No identity of infinite series is assumed in the theorems below.
-/

noncomputable section

namespace Turns.Walk

open PowerSeries

/-- Agreement of the scaled log determinant with the pressure through degree N. -/
def Through (N : ℕ) (μ : ℂ) (T : Blocks ℂ) : Prop :=
  ∀ k, 0 < k → k ≤ N → -μ * moment T k = (k : ℂ) * (Pressure.coeff k : ℂ)

theorem through_iff (N : ℕ) (μ : ℂ) (T : Blocks ℂ) :
    Through N μ T ↔ ∀ k ≤ N, coeff k (μ • ctLogDet T) =
      coeff k (PowerSeries.map (algebraMap ℚ ℂ) Pressure.series) := by
  have order (n : ℕ) : (coeff (n+1) (μ • ctLogDet T) =
      coeff (n+1) (PowerSeries.map (algebraMap ℚ ℂ) Pressure.series)) ↔
      -μ * moment T (n+1) = ((n+1 : ℕ) : ℂ) * (Pressure.coeff (n+1) : ℂ) := by
    rw [coeff_smul, smul_eq_mul, coeff_map, Pressure.coeff, Nat.cast_succ]
    have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    rw [← mul_right_inj' hn, mul_left_comm, ct_mul, mul_neg, ← neg_mul]
    rfl
  constructor
  · intro h k hk
    cases k with
    | zero =>
      rw [coeff_smul, ct_zero, smul_zero, coeff_map]
      change 0 = algebraMap ℚ ℂ (Pressure.coeff 0)
      rw [Pressure.coeff_zero, map_zero]
    | succ n => exact (order n).mpr (h _ (by omega) hk)
  · intro h k hk hN
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    exact (order n).mp (h _ hN)

variable {μ : ℂ} {N : ℕ} {T T' : Blocks ℂ}

theorem Through.transfer (h : Through N μ T) (he : ∀ k, moment T k = moment T' k) :
    Through N μ T' := by
  intro k hk hk'
  rw [← he]
  exact h k hk hk'

theorem Through.scalar_reversal {A : Mat ℂ} {B : Blocks ℂ} {c : ℂ}
    (h : Through N μ (rule A (c • 1) B)) (hN : 4 ≤ N) : c = 0 := by
  have hμ : μ ≠ 0 := by
    intro hz
    have he := h 4 (by decide) hN
    norm_num [hz, Pressure.coeff_four] at he
  have he := h 2 (by decide) (by omega)
  simpa [moment_two, Pressure.coeff_two, Matrix.trace, pow_two, hμ] using he

end Turns.Walk

namespace Turns.Cube

open Walk (Through rule)
open SpinRank (Poly HigherMoments Ranks14 Ranks16 spinPoint target)

variable {A C : Spin.Mat} {B : Walk.Blocks ℂ} {S : ℕ → Poly} {N : ℕ} {μ : ℂ}

/-- The elimination of the return block and the projector reduction require
only the coefficients up to the finite cutoff. -/
theorem SpinForm.reduction_through (hf : SpinForm A C B)
    (h : Through N μ (rule A C B)) (hN : 4 ≤ N) :
    ∃ a m n d, Through N μ (Spin.reduced a m n d) := by
  obtain ⟨P, a, c, b, x, y, w, he⟩ := hf.rule_eq
  have hg := h.transfer (fun k => (Walk.moment_gauge (fun _ => P) _ k).symm)
  rw [he] at hg
  rw [hg.scalar_reversal hN, zero_smul] at hg
  obtain ⟨d, _, hr⟩ := Spin.exists_moment_reduction a b x y w
  exact ⟨a, (b - w) / 2, (x + y) / 2, d, hg.transfer hr⟩

theorem SpinForm.match_through (hf : SpinForm A C B)
    (h : Through N μ (rule A C B)) (hN : 4 ≤ N) (hs : HigherMoments N S) :
    ∃ a m n d, SpinRank.Match N S (spinPoint a m n d) μ := by
  obtain ⟨a, m, n, d, hm⟩ := hf.reduction_through h hN
  have hr := hs.realizes a m n d
  have ht (k : ℕ) (hk : 0 < k) (hk' : k ≤ N) (v : ℂ)
      (hv : Walk.moment (Spin.reduced a m n d) k = 12 * v) :
      μ * v = -algebraMap ℚ ℂ (target k) := by
    have he := hm k hk hk'
    rw [hv] at he
    rw [target, map_div₀, map_ofNat, map_mul, map_natCast]
    change μ * v = -((k : ℂ) * (Pressure.coeff k : ℂ) / 12)
    rw [← he]
    ring
  refine ⟨a, m, n, d, hr.hOne, ?_, fun k hk => ht k (by have := hk.1; omega)
    hk.2.1 _ (hr.higher k hk)⟩
  have h4 := ht 4 (by decide) hN _ hr.fourth
  norm_num [target, Pressure.coeff_four] at h4
  exact h4

/-- The sharp certificate is already contradictory at order fourteen. -/
theorem SpinForm.no_through14 (hf : SpinForm A C B)
    (hr : Ranks14 S) (hs : HigherMoments 14 S) (μ : ℂ) :
    ¬ Through 14 μ (rule A C B) := by
  intro h
  obtain ⟨a, m, n, d, hm⟩ := hf.match_through h (by decide) hs
  exact SpinRank.no_match14 hr (spinPoint a m n d) μ hm

/-- The unprojected certificate works through order sixteen. -/
theorem SpinForm.no_through16 (hf : SpinForm A C B)
    (hr : Ranks16 S) (hs : HigherMoments 16 S) (μ : ℂ) :
    ¬ Through 16 μ (rule A C B) := by
  intro h
  obtain ⟨a, m, n, d, hm⟩ := hf.match_through h (by decide) hs
  exact SpinRank.no_match16 hr (spinPoint a m n d) μ hm

end Turns.Cube
