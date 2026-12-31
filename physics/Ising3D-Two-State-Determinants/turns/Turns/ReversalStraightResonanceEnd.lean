import Turns.ReversalStraightResonanceTransfer
import Turns.ReversalStraightResonancePair

/-!
# The four straight resonances from a single frozen logarithm

At every order represented by the truncation we sum all masks first,
then use the specialized determinant and reduce the projection to its
three choices of one, respectively two, marked inactive axes.
-/
noncomputable section
namespace Turns.Reversal.Straight.Mark.Frozen
open Finset Infinity

section Rows

variable {K : Type*} [NormedField K] [CharZero K] (x : Point K)

theorem full_single {n N : ℕ} (hn : 0 < n) (hN : n < N) :
    (∑ i : Fin 3, contract x false (2*n) {i} (fullRow K N)) =
      Axis.markedOne n (x 0) (x 1) := by
  rw [← singles x hn hN]
  exact sum_congr rfl fun i _ => contract_congr x fun _ _ hm => single_coeff N i hm

theorem pairs : ∀ m : Finset (Fin 3), m.card = 2 →
    m = {0,1} ∨ m = {2,0} ∨ m = {2,1} := by decide

theorem full_pair_one {n N : ℕ} (hn : 0 < n) (hN : n < N)
    (m : Finset (Fin 3)) (hm : m.card = 2) :
    3 * contract x true (2*n) m (fullRow K N) = twoForm n (x 2) (x 3) := by
  have ho (d : Deg) (hd : Admissible true d.1) : omitShifts d :=
    ⟨(hd.2 rfl).1,(hd.2 rfl).2.1⟩
  rcases pairs m hm with rfl | rfl | rfl
  · rw [contract_congr (G:=pairFixed K N 0 1 2) x
      (fun t ht h => pair_coeff_01 N h (ho t ht))]
    exact readTriple_pair x hn hN 0 1 2 (by decide) (by decide)
  · rw [contract_congr (G:=pairFixed K N 2 0 1) x
      (fun t ht h => pair_coeff_20 N h (ho t ht))]
    exact readTriple_pair x hn hN 2 0 1 (by decide) (by decide)
  · rw [contract_congr (G:=pairFixed K N 2 1 0) x
      (fun t ht h => pair_coeff_21 N h (ho t ht))]
    exact readTriple_pair x hn hN 2 1 0 (by decide) (by decide)

theorem full_pair {n N : ℕ} (hn : 0 < n) (hN : n < N) :
    (∑ m ∈ (univ : Finset (Fin 3)).powersetCard 2,
      contract x true (2*n) m (fullRow K N)) = Axis.markedTwo n (x 2) (x 3) := by
  apply mul_left_cancel₀ (by norm_num : (3:K) ≠ 0)
  rw [mul_sum,Axis.markedTwo_eq hn]
  rw [sum_congr rfl (fun m hm => full_pair_one x hn hN m (mem_powersetCard.mp hm).2),
    sum_const,show ((univ : Finset (Fin 3)).powersetCard 2).card = 3 by decide,
    nsmul_eq_mul,Nat.cast_ofNat]

end Rows

section Principal

variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
    {Q : ℚ} {y : K} {v : Point K} {P : Exp → ℕ → K} {a : Infinity.Input v P Q y}
    (x : Point K) (l : Infinity.LogRows a) {N : ℕ}

omit [IsUltrametricDist K] in
/-- On the four selected rows a single common cutoff suffices. The input
compares x=1 values of the raw coefficient polynomials and has no
hypothesis about their principal parts or marked support at equality. -/
theorem rawFaces (hN : 6 < N)
    (hb : ∀ d (m : Finset (Fin 3)), m.card = 1 → BareBound m 0 (l d).F)
    (he : ∀ d : Exp, weight d ≤ 12 → d 5 = 0 → ∀ t : Deg, t.1 = d →
      ((l d).F.coeff t).eval 1 = ((fullRow K N).coeff t).eval 1) : RawFaces x l := by
  constructor
  · intro n hn
    rw [transfer_odd x l (N:=N) he (by omega) (by omega)]
    exact full_single x (by omega) (by omega)
  · intro n hn
    rw [transfer_even x l (N:=N) he hb (by omega) (by omega)]
    exact full_pair x (by omega) (by omega)

end Principal
end Turns.Reversal.Straight.Mark.Frozen
