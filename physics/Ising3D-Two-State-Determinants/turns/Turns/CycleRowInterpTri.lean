import Turns.CycleRowInterp
import Turns.CycleRowTriangular

/-!
# Triangular interpolation of cyclic rows

A term at c-degree i can have d-degree at most (14-i)/2. In an
interpolation that uses this bound, each additional d-node allows
two fewer c-nodes.
-/

noncomputable section
namespace Turns.CycleRow
open Residue Polynomial
open CycleFinite (Exp weight term)

private def baseTerm (k : ℕ) (e : Exp) : Poly :=
  (k : Poly) * (MvPolynomial.X .a ^ e.a * MvPolynomial.X .b ^ e.b *
    MvPolynomial.X .x ^ e.x * MvPolynomial.X .y ^ e.y)

private theorem coeff_atom (k : ℕ) (e : Exp) (d : Poly) (i : ℕ) :
    (liftCD X (C d) ((k : Poly) * term e)).coeff i =
      if i = e.c then baseTerm k e * d ^ e.d else 0 := by
  have h : liftCD X (C d) ((k : Poly) * term e) =
      C (baseTerm k e * d ^ e.d) * X ^ e.c := by
    simp only [liftCD, term, baseTerm, map_mul, map_pow, map_natCast,
      MvPolynomial.eval₂Hom_X']
    ac_rfl
  rw [h, coeff_C_mul_X_pow]

variable {B w n a b B' w' a' b' : ℕ} {p q : Poly}

/-- The coefficient of c^i is polynomial in d with the remaining weight bound. -/
theorem Valid.coeff_bound (hp : Valid B w n a b p) (i : ℕ) :
    ∃ P : Polynomial Poly, P.natDegree ≤ (n-i)/2 ∧ ∀ d,
      P.eval d = (liftCD X (C d) p).coeff i := by
  obtain ⟨P, hP, -, -⟩ := hp
  induction hP with
  | zero => exact ⟨0, by simp, by simp⟩
  | atom k e he =>
    by_cases hi : i = e.c
    · refine ⟨C (baseTerm k e) * X ^ e.d, ?_, ?_⟩
      · apply le_trans (natDegree_C_mul_le _ _)
        rw [natDegree_X_pow]
        unfold weight at he
        omega
      · intro d
        rw [coeff_atom, ite_eq_left hi, eval_mul, eval_C, eval_pow, eval_X]
    · exact ⟨0, by simp, fun d => by rw [coeff_atom, ite_eq_right hi, eval_zero]⟩
  | add _ _ h₁ h₂ =>
    obtain ⟨P,hP,eP⟩ := h₁
    obtain ⟨Q,hQ,eQ⟩ := h₂
    exact ⟨P+Q, (natDegree_add_le _ _).trans (max_le hP hQ),
      fun d => by rw [eval_add, eP, eQ, map_add, coeff_add]⟩

private theorem Valid.degree_c (hp : Valid B w n a b p) (d : Poly) :
    (liftCD X (C d) p).natDegree ≤ n := by
  apply Nat.le_of_lt_succ
  apply hp.degree_lt _ _ (Nat.succ_pos n)
  intro e he
  unfold weight at he
  simp only [natDegree_C, natDegree_X, Nat.mul_one, Nat.mul_zero, Nat.add_zero]
  omega

/-- Weighted triangular interpolation for any upper bound on the row weight. -/
theorem Valid.interpolateTri_weight {m : ℕ} (hp : Valid B w n a b p)
    (hq : Valid B' w' n a' b' q) (hn : n ≤ m)
    (Q : Fin (m/2+1) → Poly) (hQ : Function.Injective Q)
    (L : Fin (m+1) → Poly) (hL : Function.Injective L)
    (h : ∀ i j, 2*i.val + j.val ≤ m → σCD (L j) (Q i) p = σCD (L j) (Q i) q) :
    p = q := by
  let F := fun d : Poly => liftCD X (C d) p - liftCD X (C d) q
  have hb : ∀ i ≤ m, ∃ P : Polynomial Poly, P.natDegree ≤ (m-i)/2 ∧
      ∀ d, P.eval d = (F d).coeff i := by
    intro i _
    obtain ⟨P,hP,eP⟩ := hp.coeff_bound i
    obtain ⟨Q,hR,eR⟩ := hq.coeff_bound i
    refine ⟨P-Q, (natDegree_sub_le _ _).trans ?_, ?_⟩
    · omega
    · intro d
      unfold F
      rw [eval_sub, eP, eR, coeff_sub]
  have hf : ∀ d, (F d).natDegree ≤ m := fun d =>
    (natDegree_sub_le _ _).trans ((max_le (hp.degree_c d) (hq.degree_c d)).trans hn)
  have hz : ∀ i, F (Q i) = 0 := by
    apply triangular_weight F Q L hQ hL hb hf
    intro i j hij
    unfold F
    rw [eval_sub, eval_liftCD, eval_liftCD, eval_C, eval_X, h i j hij, sub_self]
  apply hp.interpolateD_weight hq hn Q hQ
  intro i
  have he := congrArg (Polynomial.eval (MvPolynomial.X Var.c)) (sub_eq_zero.mp (hz i))
  simpa only [eval_liftCD, eval_X, eval_C, σD] using he

/-- At weight fourteen the triangle uses 64 of the 120 pairs of nodes. -/
theorem Valid.interpolateTri (hp : Valid B w n a b p) (hq : Valid B' w' n a' b' q)
    (hn : n ≤ 14) (Q : Fin 8 → Poly) (hQ : Function.Injective Q)
    (L : Fin 15 → Poly) (hL : Function.Injective L)
    (h : ∀ i j, 2*i.val + j.val ≤ 14 → σCD (L j) (Q i) p = σCD (L j) (Q i) q) :
    p = q :=
  hp.interpolateTri_weight hq hn Q hQ L hL h

end Turns.CycleRow
