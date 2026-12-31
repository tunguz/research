import Turns.ReversalNorm
import Turns.ReversalNormCalcData

/-!
# Recovering the four test coefficients from the integer ghosts

Compute with exact integers up to the last operation. The degree-by-degree
recurrence and every division through degree 72 are checked in the kernel.
-/

namespace Turns.ReversalNorm
open PowerSeries

private def table (j : Fin 7) : ℕ → ℕ → ℤ
  | 0 => fun i => if i = 0 then 1 else 0
  | n+1 =>
    let T := table j n
    fun i => if i = n+1 then
      ((List.range (n+1)).map fun k => ghostTable j (k+1) * T (n-k)).sum / (n+1 : ℤ)
    else T i

def exponential (j : Fin 7) (n : ℕ) := table j n n

set_option maxHeartbeats 0 in
private theorem recurrence_check :
    ∀ j : Fin 7, ∀ m : Fin 72,
      (m.val + 1 : ℤ) * exponential j (m.val+1) =
        ((List.range (m.val+1)).map fun k =>
          ghostTable j (k+1) * exponential j (m.val-k)).sum := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem residues_check :
    ∀ j : Fin 7, (∀ m : Fin 6, exponential j (m.val+1) % 3 = 0) ∧
      ∀ k : Fin 4, exponential j (18*(k.val+1)) % 3 = (normRow j k : ℤ) := by
  decide +kernel

private theorem range_sum (n : ℕ) (f : ℕ → ℤ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

theorem exponential_eq {A : PowerSeries ℤ} {j : Fin 7}
    (hA : constantCoeff A = 1)
    (h : ∀ n : ℕ, n < 72 → (↑(n+1 : ℕ) : ℤ) * coeff (n+1) A =
      ∑ k ∈ Finset.range (n+1), ghostTable j (k+1) * coeff (n-k) A)
    (n : ℕ) (hn : n ≤ 72) : coeff n A = exponential j n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rw [coeff_zero_eq_constantCoeff_apply, hA]
      rfl
    | succ n =>
      have e := recurrence_check j ⟨n,by omega⟩
      dsimp only at e
      rw [range_sum] at e
      apply mul_left_cancel₀ (by omega : (↑(n+1 : ℕ) : ℤ) ≠ 0)
      rw [h n (by omega), Nat.cast_add, Nat.cast_one, e]
      exact Finset.sum_congr rfl (fun i _ => by rw [ih (n-i) (by omega) (by omega)])

/-- The integer lift of the determinant supplies the full integer recurrence,
including the factors divisible by three. -/
theorem isolated_of_ghosts {A : PowerSeries ℤ} {j : Fin 7}
    (hA : constantCoeff A = 1)
    (h : ∀ n : ℕ, n < 72 → (↑(n+1 : ℕ) : ℤ) * coeff (n+1) A =
      ∑ k ∈ Finset.range (n+1), ghostTable j (k+1) * coeff (n-k) A)
    (F : Type*) [Field F] [CharP F 3] :
    IsolatedNorm j (PowerSeries.map (Int.castRingHom F) A) := by
  have hc (n) (hn : n ≤ 72) :
      coeff n (PowerSeries.map (Int.castRingHom F) A) = ((exponential j n % 3 : ℤ) : F) := by
    rw [coeff_map, exponential_eq hA h n hn]
    exact CharP.intCast_eq_intCast_mod F 3
  constructor
  · intro n hn hu
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [hc _ (by omega), show exponential j (k+1) % 3 = 0 from
      (residues_check j).1 ⟨k,by omega⟩, Int.cast_zero]
  · intro k
    rw [hc _ (by omega), (residues_check j).2 k, Int.cast_natCast]

end Turns.ReversalNorm
