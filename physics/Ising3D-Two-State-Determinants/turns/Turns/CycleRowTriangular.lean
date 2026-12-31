import Mathlib.Algebra.Polynomial.Roots

/-!
# Triangular interpolation in two weighted variables

After the first i specializations in the weight-two variable vanish,
all coefficients of degree greater than n−2i in the weight-one variable
vanish identically. The next specialization needs only n+1−2i values.
This saves 56 of the 120 comparisons in the fourteenth-order check.
-/
namespace Turns.CycleRow
open Polynomial
variable {R : Type*} [CommRing R] [IsDomain R]

private theorem initial_zeros {m n : ℕ} (P : Polynomial R)
    (x : Fin n → R) (hx : Function.Injective x) (hm : m ≤ n)
    (hd : P.natDegree < m) (h : ∀ i : Fin n, i.val < m → P.eval (x i) = 0) :
    P = 0 := by
  have hcast : Function.Injective (fun i : Fin m => x (Fin.castLE hm i)) := by
    intro i j he
    exact Fin.ext (congrArg (@Fin.val n) (hx he))
  refine Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ hcast ?_ ?_
  · intro i
    rw [eval_zero]
    exact h _ i.isLt
  · rw [Fintype.card_fin, natDegree_zero, max_eq_left (Nat.zero_le _)]
    exact hd

theorem triangular_weight {n : ℕ} (F : R → Polynomial R)
    (Q : Fin (n/2+1) → R) (L : Fin (n+1) → R)
    (hQ : Function.Injective Q) (hL : Function.Injective L)
    (hb : ∀ i ≤ n, ∃ P : Polynomial R, P.natDegree ≤ (n-i)/2 ∧ ∀ d, P.eval d = (F d).coeff i)
    (hf : ∀ d, (F d).natDegree ≤ n)
    (h : ∀ (i : Fin (n/2+1)) (j : Fin (n+1)),
      2 * i.val + j.val ≤ n → (F (Q i)).eval (L j) = 0) :
    ∀ i : Fin (n/2+1), F (Q i) = 0 := by
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    apply initial_zeros _ L hL (m := n+1-2*i.val) (by omega)
    · suffices (F (Q i)).natDegree ≤ n-2*i.val by omega
      apply natDegree_le_iff_coeff_eq_zero.mpr
      intro k hk
      by_cases hkn : k ≤ n
      · obtain ⟨P,hP,he⟩ := hb k hkn
        have hz : P = 0 := by
          apply initial_zeros _ Q hQ (m := i.val) (by omega) (by omega)
          intro j hj
          rw [he, ih j hj, coeff_zero]
        rw [← he, hz, eval_zero]
      · exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hf _) (by omega))
    · intro j hj
      exact h i j (by omega)

theorem triangular (F : R → Polynomial R) (Q : Fin 8 → R) (L : Fin 15 → R)
    (hQ : Function.Injective Q) (hL : Function.Injective L)
    (hb : ∀ i ≤ 14, ∃ P : Polynomial R, P.natDegree ≤ (14-i)/2 ∧ ∀ d, P.eval d = (F d).coeff i)
    (hf : ∀ d, (F d).natDegree ≤ 14)
    (h : ∀ (i : Fin 8) (j : Fin 15), 2 * i.val + j.val ≤ 14 → (F (Q i)).eval (L j) = 0) :
    ∀ i : Fin 8, F (Q i) = 0 :=
  triangular_weight (n := 14) F Q L hQ hL hb hf h

end Turns.CycleRow
