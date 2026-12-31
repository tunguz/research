import Turns.ReversalStraightResonancePower
import Turns.ReversalStraightExtraction

/-!
# Applying the two projection operators to the frozen logarithm

The cutoff N may be any integer greater than half the selected
weight. The equalities below therefore apply to the all-orders rows
regardless of the chosen stabilization bound.
-/
noncomputable section
namespace Turns.Reversal.Straight.Mark.Frozen
open Finset
open scoped Polynomial

variable {K : Type*} [NormedField K] [CharZero K] (x : Point K)

def contract (s : Bool) (w : ℕ) (m : Finset (Fin 3)) : Rep K[X] →+ K where
  toFun F := read x s w m (cost0 m F)
  map_zero' := by
    have hz : cost0 m (0 : Rep K[X]) = 0 := Lowest.zero.eq
    rw [hz,map_zero]
  map_add' := by
    intros
    rw [cost0,layer_add,map_add]
    rfl

theorem three_C (v : K) : 3 * C (v/3) = C v := by
  rw [show (3 : Rep K) = AddMonoidAlgebra.single 0 3 by
    exact (map_ofNat (AddMonoidAlgebra.singleZeroRingHom : K →+* Rep K) 3).symm]
  rw [C,C,AddMonoidAlgebra.single_mul_single,zero_add]
  congr 1
  field_simp

theorem contract_divided {s : Bool} {w N : ℕ} {m : Finset (Fin 3)}
    {F : Rep K[X]} {f : Rep K} (hl : Lowest m 0 F (1+f)) :
    3 * contract x s w m (divided N F) =
      ∑ j ∈ range N, read x s w m (piece f j) := by
  change 3 * read x s w m (layer m 0 (logSum N _ F)) = _
  rw [(hl.log N _).eq]
  have ha (z : Rep K) : (3:K)*read x s w m z = read x s w m (3*z) := by
    simpa only [nsmul_eq_mul,Nat.cast_ofNat] using (map_nsmul (read x s w m) 3 z).symm
  rw [ha]
  simp only [logSum,Polynomial.eval_C,add_sub_cancel_left,
    mul_sum,← mul_assoc,three_C,piece,map_sum]

theorem first_divided {n N : ℕ} (hn : 0 < n) (hN : n < N)
    (i j k : Fin 3) (hj : j ≠ i) (hk : k ≠ i) (p q : Option K) :
    3 * contract x false (2*n) {i} (divided N (firstDet i j k p q)) =
      logScale K n * (x 0+x 1*(shift p + shift q))^n * (lead n : K) := by
  rw [contract_divided x (first_low i j k hj hk p q)]
  simp only [read_first_term x i p q hn]
  rw [sum_ite_eq,ite_eq_left (mem_range.mpr hN)]

theorem second_divided {n N : ℕ} (hn : 0 < n) (hN : n < N)
    (i j k : Fin 3) (hi : i ≠ j) (hk : k ∉ ({i,j} : Finset (Fin 3))) (p : Option K) :
    3 * contract x true (2*n) {i,j} (divided N (secondDet i j k p)) =
      twoForm n (x 2) (x 3) := by
  rw [contract_divided x (second_low i j k hk p)]
  simp only [read_second_term x hi hn,sum_neg_distrib]
  rw [Axis.twoForm_log hn]
  congr 1
  symm
  apply sum_subset (range_mono hN)
  intro j _ hj
  rw [mem_range] at hj
  rw [Axis.term_zero (by omega)]
  simp

def readTriple (s : Bool) (w : ℕ) (m : Finset (Fin 3)) : Rep K[X] →+ K where
  toFun F := 3 * contract x s w m F
  map_zero' := by rw [map_zero,mul_zero]
  map_add' := by intros; rw [map_add,mul_add]

omit [CharZero K] in
theorem readTriple_eq (s : Bool) (w : ℕ) (m : Finset (Fin 3)) (F : Rep K[X]) :
    readTriple x s w m F = 3 * contract x s w m F := rfl

section Add
variable {A B : Type*} [CommRing A] [CommRing B]

theorem times_six (f : A →+ B) (a : A) : f (6*a) = 6*f a := by
  simpa only [nsmul_eq_mul,Nat.cast_ofNat] using map_nsmul f 6 a

theorem times_twelve (f : A →+ B) (a : A) : f (12*a) = 12*f a := by
  simpa only [nsmul_eq_mul,Nat.cast_ofNat] using map_nsmul f 12 a
end Add

theorem readTriple_single {n N : ℕ} (hn : 0 < n) (hN : n < N) (i : Fin 3) :
    readTriple x false (2*n) {i} (singleFixed K N i) =
      let G := fun c : K => logScale K n * (x 0-c*x 1)^n * (lead n : K)
      G 0 + (if i = 0 then 0 else 6 * (G 1-G 0)) +
        (if i = 2 then 12 * (G 2-G 1-(G 1-G 0)) else 0) := by
  have hh (j k : Fin 3) (hj : j ≠ i) (hk : k ≠ i) (p q : Option K) :
      readTriple x false (2*n) {i} (divided N (firstDet i j k p q)) =
      logScale K n * (x 0+x 1*(shift p + shift q))^n * (lead n : K) :=
    first_divided x hn hN i j k hj hk p q
  have hj : (if i = 0 then (1:Fin 3) else 0) ≠ i := by fin_cases i <;> decide
  have hk : (if i = 2 then (1:Fin 3) else 2) ≠ i := by fin_cases i <;> decide
  simp only [singleFixed,delta,map_add,apply_ite,map_zero,times_six,times_twelve,map_sub,
    hh _ _ hj hk,shift]
  split_ifs <;> ring

theorem readTriple_pair {n N : ℕ} (hn : 0 < n) (hN : n < N)
    (i j k : Fin 3) (hi : i ≠ j) (hk : k ∉ ({i,j} : Finset (Fin 3))) :
    readTriple x true (2*n) {i,j} (pairFixed K N i j k) = twoForm n (x 2) (x 3) := by
  have hh (p : Option K) :
      readTriple x true (2*n) {i,j} (divided N (secondDet i j k p)) = twoForm n (x 2) (x 3) :=
    second_divided x hn hN i j k hi hk p
  simp only [pairFixed,delta,map_add,apply_ite,times_six,map_sub,
    hh,sub_self,mul_zero,ite_self,add_zero]

theorem singles {n N : ℕ} (hn : 0 < n) (hN : n < N) :
    (∑ i : Fin 3, contract x false (2*n) {i} (singleFixed K N i)) =
      Axis.markedOne n (x 0) (x 1) := by
  apply mul_left_cancel₀ (by norm_num : (3:K) ≠ 0)
  rw [mul_sum,Axis.markedOne_eq hn,Axis.oneForm_log hn]
  simp only [← readTriple_eq,readTriple_single x hn hN,Fin.sum_univ_three]
  norm_num [logScale,partner]
  ring

end Turns.Reversal.Straight.Mark.Frozen
