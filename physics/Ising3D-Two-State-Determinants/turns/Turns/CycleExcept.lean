import Turns.CycleExceptLift
import Turns.CyclicDescent

/-!
# The cyclic exceptional point cannot lift to a pressure match

The equality of the reduced matrices gives equality of the reduced
norms. The lift for the finite calculation takes the exceptional form
over the original domain, where the integer recursion is unambiguous.
-/
noncomputable section
namespace Turns.CycleExcept
open Walk PowerSeries
variable {O K : Type*} [CommRing O] [IsDomain O] [CharZero O] [Field K] [CharP K 3]

private theorem table_rec (n : ℕ) (hn : n+1 ≤ 36) :
    (↑(n+1 : ℕ) : ℤ) * Residue.normTable (n+1) =
      ∑ k ∈ Finset.range (n+1), Residue.ghost (k+1) * Residue.normTable (n-k) := by
  rw [Residue.normTable_correct.2 (n+1) (by omega) hn]
  simp only [Residue.ghost, ite_mul, zero_mul, ← Finset.sum_filter]
  refine Finset.sum_bij (fun j _ => 4 * (j+1) - 1) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at *
    omega
  · intro j _ k _ heq
    omega
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    refine ⟨(k+1)/4 - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro j _
    rw [show (4*(j+1)-1+1) / 4 = j+1 by omega, show n+1-4*(j+1) = n-(4*(j+1)-1) by omega]

/-- The reference lift has precisely the integer table, scaled by the
common factor c in each degree. -/
theorem norm_constantBlock (c i : O) (hi : i^2 = -1) (n : ℕ) (hn : n ≤ 36) :
    coeff n (normSeries (constantBlock (weights c i))) =
      c ^ n * (Residue.normTable n : O) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [coeff_zero_eq_constantCoeff_apply, normSeries_constant, pow_zero,
        one_mul, Residue.normTable_correct.1, Int.cast_one]
    | succ n =>
      have h := congrArg (Int.castRingHom O) (table_rec n hn)
      simp only [Int.coe_castRingHom, Int.cast_mul, Int.cast_natCast, Int.cast_sum] at h
      apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n) :
        (↑(n+1 : ℕ) : O) ≠ 0)
      rw [normSeries_rec, mul_left_comm (↑(n+1 : ℕ) : O), h, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro k hk
      have hk' := Finset.mem_range.mp hk
      rw [ghost_eq c i hi, ih (n-k) (by omega) (by omega),
        show c^(n+1) = c^(k+1) * c^(n-k) by rw [← pow_add, show k+1+(n-k) = n+1 by omega]]
      ac_rfl

omit [IsDomain O] [CharZero O] [CharP K 3] in
private theorem equal_reductions (ρ : O →+* K) (p : Fin 7 → O) (c i : O)
    (h0 : ρ (p 0) = (1-ρ i)*ρ c) (h1 : ρ (p 1) = (1+ρ i)*ρ c)
    (h2 : ρ (p 2) = (1-ρ i)*ρ c) (h3 : ρ (p 3) = (1+ρ i)*ρ c)
    (h4 : ρ (p 4) = (1-ρ i)*ρ c) (h5 : ρ (p 5) = (1+ρ i)*ρ c)
    (h6 : ρ (p 6) = 0) :
    mapBlocks ρ (CyclicDescent.model p) = mapBlocks ρ (constantBlock (weights c i)) := by
  funext u v
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp only [CyclicDescent.model, mapBlocks, rule, cyclicTurns, Matrix.map_apply] <;>
    split_ifs <;> simp [constantBlock, weights, h0,h1,h2,h3,h4,h5,h6]

omit [CharP K 3] in
theorem norm_reduced (ρ : O →+* K) {T : Blocks O} (c i : O) (hi : i^2 = -1)
    (h : mapBlocks ρ T = mapBlocks ρ (constantBlock (weights c i))) :
    Residue.NormReduction (PowerSeries.map ρ (normSeries T)) (ρ c) := by
  rw [map_normSeries, h, ← map_normSeries]
  refine ⟨Residue.normTable, Residue.normTable_correct, ?_⟩
  intro n hn
  rw [coeff_map, norm_constantBlock c i hi n hn, map_mul, map_pow, map_intCast]

/-- The exceptional residue is excluded at any scale, without extra hypotheses
on the multiplicative constant term or its reduction. -/
theorem exclude (ρ : O →+* K) (p : Fin 7 → O) (c i : O) (hi : i^2 = -1) (hc : ρ c ≠ 0)
    (h0 : ρ (p 0) = (1-ρ i)*ρ c) (h1 : ρ (p 1) = (1+ρ i)*ρ c)
    (h2 : ρ (p 2) = (1-ρ i)*ρ c) (h3 : ρ (p 3) = (1+ρ i)*ρ c)
    (h4 : ρ (p 4) = (1-ρ i)*ρ c) (h5 : ρ (p 5) = (1+ρ i)*ρ c)
    (h6 : ρ (p 6) = 0) {s : O}
    (hs : (∃ e : ℕ, (3 : O) ∣ s ^ e) ∨ ρ s ≠ 0)
    (hm : Euler.PressureRows s
      (mk (fun n => if n = 0 then 0 else -Walk.moment (CyclicDescent.model p) n))) : False :=
  hm.exclude_exceptional ρ (normSeries_constant _) (normSeries_derivative _) hs hc
    (norm_reduced ρ c i hi (equal_reductions ρ p c i h0 h1 h2 h3 h4 h5 h6))

end Turns.CycleExcept
