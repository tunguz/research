import Turns.ReversalStraightResonanceInputs
import Turns.ReversalStraightAxis

/-!
# Laurent projection of each logarithm power of the normalized determinant

One marked axis forces the logarithm length. For two marked axes the
parameter weight extraction is a reflected binomial coefficient. All
computations are over the field before any residue is taken.
-/
noncomputable section
namespace Turns.Reversal.Straight.Mark.Frozen
open Finset Infinity
open PowerSeries (coeff X)
open scoped PowerSeries

def exps (m : Finset (Fin 3)) (j : ℕ) : Rays := fun i => if i ∈ m then -(j:ℤ) else 0

theorem marked_exps (m : Finset (Fin 3)) {j : ℕ} (hj : 0 < j) :
    marked (exps m j) = m := by
  ext i
  rw [marked,Finset.mem_filter,exps]
  split <;> simp_all

theorem prod_exps (K : Type*) [CommRing K] (m : Finset (Fin 3)) {j : ℕ} (hj : 0 < j) :
    (∏ i, axisTop K (exps m j i)) = (lead j : K)^m.card := by
  have hz : axisTop K 0 = 1 := by simp [axisTop]
  have hn : axisTop K (-(j:ℤ)) = (lead j : K) := by
    simp [axisTop,lead,hj,show ((j:ℤ)-1).toNat = j-1 by omega]
  have he (i : Fin 3) : axisTop K (exps m j i) = if i ∈ m then (lead j : K) else 1 := by
    unfold exps
    split <;> assumption
  simp only [he,← prod_filter]
  have hf : univ.filter (fun i => i ∈ m) = m := by ext; simp
  rw [hf,prod_const]

theorem first_exps (i : Fin 3) (j : ℕ) :
    j • (Pi.single i (-1) : Rays) = exps {i} j := by
  ext k
  by_cases hk : k = i <;> simp [exps,hk]

theorem second_exps {i l : Fin 3} (hi : i ≠ l) (j : ℕ) :
    j • ((Pi.single i (-1) : Rays) + Pi.single l (-1)) = exps {i,l} j := by
  ext k
  by_cases hk : k = i
  · subst k
    simp [exps,hi]
  by_cases hl : k = l <;> simp [exps,hk,hl,hi.symm]

section Pure
variable {K : Type*} [CommRing K]

theorem first_pure (i : Fin 3) (p q : Option K) (j : ℕ) :
    Pure false (exps {i} j) ((firstHead i p q)^j) := by
  rw [← first_exps]
  exact ((Pure.rail i).right ((Pure.prm 0 (by simp [Admissible,bare])).add ((Pure.prm 1 (by simp [Admissible,bare])).left
    ((Pure.scalar (shift p)).add (Pure.scalar (shift q)))))).pow j

theorem second_pure {i l : Fin 3} (hi : i ≠ l) (j : ℕ) :
    Pure true (exps {i,l} j) ((secondHead i l : Rep K)^j) := by
  rw [← second_exps hi]
  have hh := ((Pure.prm (s:=true) (K:=K) 2 (by simp [Admissible,bare])).add
    ((Pure.prm 3 (by simp [Admissible,bare])).left Pure.time)).zeroPow 2
  exact (((Pure.rail i).right hh.neg).mul (Pure.rail l)).pow j

end Pure

variable {K : Type*} [NormedField K] (x : Point K)


def piece (F : Rep K) (j : ℕ) := C (logScale K j) * F^j

theorem piece_zero (F : Rep K) : piece F 0 = 0 := by
  simp [piece,C,logScale]

theorem first_eval (i : Fin 3) (p q : Option K) :
    evaluate x (firstHead i p q) =
      PowerSeries.C (x 0+x 1*(shift p + shift q)) * X^2 := by
  simp only [firstHead,map_add,map_mul,ev_param,ev_axis,ev_C,
    show wt 0 = 2 from rfl,show wt 1 = 2 from rfl]
  ring

theorem second_eval (i l : Fin 3) :
    evaluate x (secondHead i l) =
      -((PowerSeries.C (x 3) + PowerSeries.C (x 2)*X)*X)^2 := by
  simp only [secondHead,map_neg,map_pow,map_add,map_mul,ev_param,ev_axis,ev_tau,
    show wt 2 = 2 from rfl,show wt 3 = 1 from rfl]
  ring

theorem read_first_term (i : Fin 3) (p q : Option K) {n : ℕ} (hn : 0 < n) (j : ℕ) :
    read x false (2*n) {i} (piece (firstHead i p q) j) =
      if n = j then logScale K n * (x 0+x 1*(shift p + shift q))^n * (lead n : K) else 0 := by
  by_cases hj : j = 0
  · subst j; simp [piece_zero,hn.ne']
  have hp := (first_pure i p q j).right (Pure.scalar (logScale K j))
  rw [piece,read_pure x _ _ hp (marked_exps _ (Nat.pos_of_ne_zero hj)),prod_exps _ _ (Nat.pos_of_ne_zero hj),
    card_singleton,pow_one,map_mul,ev_C,map_pow,first_eval,mul_pow,← map_pow,← pow_mul,
    PowerSeries.coeff_C_mul,PowerSeries.coeff_C_mul,PowerSeries.coeff_X_pow]
  by_cases hh : n = j
  · subst n; simp
  simp [hh]

theorem reflected (V B : K) {n j : ℕ} (hj : j ≤ n) :
    coeff (2*n) (((PowerSeries.C B + PowerSeries.C V * X)*X)^(2*j)) =
      if n ≤ 2*j then coeff (4*j-2*n)
        ((PowerSeries.C V + PowerSeries.C B * X)^(2*j)) else 0 := by
  rw [mul_pow,PowerSeries.coeff_mul_X_pow',ite_eq_left (by omega : 2*j ≤ 2*n),
    Axis.shift_coeff]
  split
  next h =>
    rw [Axis.shift_coeff,show 2*j-(2*n-2*j)=4*j-2*n by omega,
      show 2*j-(4*j-2*n)=2*n-2*j by omega,
      Nat.choose_symm_of_eq_add (by omega : 2*j = (2*n-2*j)+(4*j-2*n))]
    ring
  next h =>
    rw [Nat.choose_eq_zero_of_lt (by omega : 2*j < 2*n-2*j)]
    simp

theorem log_sign (j : ℕ) :
    logScale K j * (-1)^j = -1/(j:K) := by
  rw [logScale,pow_succ]
  have hh : (-1:K)^j * (-1)^j = 1 := by rw [← mul_pow,neg_mul_neg,one_mul,one_pow]
  linear_combination -(j:K)⁻¹ * hh

theorem read_second_term [CharZero K] {i l : Fin 3} (hi : i ≠ l) {n : ℕ} (hn : 0 < n) (j : ℕ) :
    read x true (2*n) {i,l} (piece (secondHead i l) j) =
      -(if n ≤ 2*j then Axis.logTerm j n (x 2) (x 3) else 0) := by
  by_cases hj : j = 0
  · subst j
    simp [piece_zero,hn.ne']
  have hp := (second_pure (K:=K) hi j).right (Pure.scalar (logScale K j))
  rw [piece,read_pure x _ _ hp (marked_exps _ (Nat.pos_of_ne_zero hj)),prod_exps _ _ (Nat.pos_of_ne_zero hj),
    card_pair hi,map_mul,ev_C,map_pow,second_eval,PowerSeries.coeff_C_mul]
  let Y := ((PowerSeries.C (x 3) + PowerSeries.C (x 2) * X) * X : K⟦X⟧)
  have hs : logScale K j * coeff (2*n) ((-Y^2)^j) =
      (-1/(j:K))*coeff (2*n) (Y^(2*j)) := by
    rw [show -Y^2 = PowerSeries.C (-1)*Y^2 by simp,mul_pow,← map_pow,← pow_mul,
      PowerSeries.coeff_C_mul,← mul_assoc,log_sign]
  rw [hs]
  by_cases h : j ≤ n
  · rw [reflected _ _ h]
    split <;> simp [Axis.logTerm]
    ring
  · rw [Axis.term_zero (by omega)]
    dsimp only [Y]
    rw [mul_pow,PowerSeries.coeff_mul_X_pow',ite_eq_right (by omega : ¬2*j ≤ 2*n)]
    simp

end Turns.Reversal.Straight.Mark.Frozen
