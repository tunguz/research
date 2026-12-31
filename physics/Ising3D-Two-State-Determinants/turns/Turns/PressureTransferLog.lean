import Ising.PaperII.Cubic.Coefficients.Finite

/-!
# Integer logarithm coefficients for a single box

Write `A(u) = 1 + ∑ cᵢ uⁱ` and `dᵢ = i [uⁱ] log A(u)`. Comparing coefficients
of `(log A)' A = A'` gives a triangular recursion over the integers. We keep a
table of previously computed `dᵢ`, so this needs no division in the kernel.
-/

namespace Turns.Pressure

open Ising3D

private def logTable (c : ℕ → ℕ) : ℕ → ℕ → ℤ
  | 0 => fun _ ↦ 0
  | n + 1 =>
    let d := logTable c n
    fun i ↦ if i = n + 1 then
      ((n + 1 : ℕ) : ℤ) * c (n + 1) -
        ((List.range n).map fun p ↦ d (p + 1) * c (n - p)).sum
    else d i

/-- Compute `n [u^n] log A(u)` for input coefficients in degrees `1,…,n`. -/
def boxLogScaled (n : ℕ) (c : ℕ → ℕ) : ℤ := logTable c n n

/-- The logarithm recurrence at index `n` uses no higher input coefficients. -/
theorem boxLogScaled_congr {n : ℕ} {c d : ℕ → ℕ} (h : ∀ i ≤ n, c i = d i) :
    boxLogScaled n c = boxLogScaled n d := by
  have ht : logTable c n = logTable d n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have hs := ih (fun i hi ↦ h i (by omega))
      have hu : ∀ p, c (n - p) = d (n - p) := fun p ↦ h _ (by omega)
      simp only [logTable, hs, h (n + 1) le_rfl, hu]
  rw [boxLogScaled, boxLogScaled, ht]

private theorem listSum_eq (n : ℕ) (f : ℕ → ℤ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

private theorem logTable_eq (c : ℕ → ℕ) (A : PowerSeries ℚ)
    (hA : PowerSeries.constantCoeff A = 1)
    (hc : ∀ i, PowerSeries.coeff i A = (c i : ℚ))
    (n i : ℕ) (hi : i ≤ n) :
    (logTable c n i : ℚ) = (i : ℚ) *
      PowerSeries.coeff i ((PowerSeries.log ℚ).subst (A - 1)) := by
  induction n generalizing i with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hi
    simp [logTable]
  | succ n ih =>
    by_cases he : i = n + 1
    · subst i
      have h := cubAG_nw_coeff_rec A hA n
      rw [Finset.sum_range_succ, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply,
        hA, mul_one, hc] at h
      simp only [logTable, ↓reduceIte, listSum_eq]
      push_cast
      rw [← h, sub_eq_iff_eq_add, add_comm, add_right_inj]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [ih _ (Finset.mem_range.mp hp), hc, Nat.cast_succ]
    · simp only [logTable, he, ↓reduceIte]
      exact ih i (by omega)

/-- For the free box the input coefficient `c i` counts even subgraphs with
`2 i` bonds. Thus the logarithm in the walk variable has this scaled coefficient
at degree `2 n`. -/
theorem boxLogScaled_eq (n : ℕ) (c : ℕ → ℕ) (m : Fin 3 → ℕ)
    (hc : ∀ i : ℕ, (isoPoly (bonds (box m))).coeff i = (c i : ℤ)) :
    (boxLogScaled n c : ℚ) = (n : ℚ) * PowerSeries.coeff (2 * n) (cubAG_logP m) := by
  rw [cubAG_coeff_logP_two_mul, boxLogScaled]
  refine logTable_eq c (cubAG_Au m) (cubAG_constantCoeff_Au m) ?_ n n le_rfl
  intro i
  rw [cubAG_Au, cubAG_Aser, PowerSeries.coeff_mk]
  have ha : cubAG_A m i = (c i : ℚ) := by
    rw [cubAG_A_eq_coeff_isoPoly, hc, Int.cast_natCast]
  split_ifs with h
  · rw [← ha, h, cubAG_A_zero]
  · exact ha

end Turns.Pressure
