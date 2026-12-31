import Turns.CycleTraceRootDefs

/-!
# Derivative of an unrooted trace as a rooted sum

Differentiation distinguishes one factor. Each of the `r` positions gives
the same trace after cyclic permutation. Rotating the three axes then
normalizes the axis of the distinguished position to zero. Both
multiplicities are exact in the coefficient ring, including when three
divides the length. No period or primitivity assumption on words is used.
-/

namespace Turns.CycleTraceRoot

open CyclicAlgebra Matrix Finset

variable {R S ι : Type*} [CommRing R] [CommRing S] [Fintype ι] [DecidableEq ι]

section Derivative

variable (D : R →+ R) (leib : ∀ a b, D (a*b) = D a*b+a*D b)

include leib in
omit [DecidableEq ι] in
theorem derivative_mul (A B : Matrix ι ι R) :
    (A * B).map D = A.map D * B + A * B.map D := by
  ext i k
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, leib, Finset.sum_add_distrib,
    Matrix.add_apply]

include leib in
theorem derivative_pow_aux (A : Matrix ι ι R) (n k : ℕ) :
    ((A^(n+1)).map D * A^k).trace =
    ((n+1 : ℕ) : R) * (A.map D * A^(n+k)).trace := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ A (n+1), derivative_mul D leib, add_mul, trace_add,
      mul_assoc, ← pow_succ', ih, trace_mul_cycle, ← pow_add, trace_mul_comm _ (A.map D)]
    rw [show k+(n+1) = n+1+k by omega, show n+(k+1) = n+1+k by omega,
      Nat.cast_succ (n+1), add_mul, one_mul]

include leib in
theorem trace_pow_derivative (A : Matrix ι ι R) (n : ℕ) :
    D (A^(n+1)).trace = ((n+1 : ℕ) : R) * (A.map D * A^n).trace := by
  simpa only [pow_zero, mul_one, Nat.add_zero, Matrix.trace, Matrix.diag_apply,
    Matrix.map_apply, map_sum] using derivative_pow_aux D leib A n 0

end Derivative

section Words

private theorem path (N M : Matrix ι ι R) (i j : ι) (n : ℕ) :
    (N * M^n) i j = ∑ w : Fin n → ι, ∏ k : Fin (n+1),
      (if k = 0 then N else M) (Fin.cons (α := fun _ => ι) i w k) (Fin.snoc (α := fun _ => ι) w j k) := by
  induction n generalizing N i with
  | zero =>
    simp
    exact congrArg (N i) (Fin.snoc_last (α := fun _ : Fin 1 => ι) j default).symm
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply, ← (Fin.consEquiv (fun _ : Fin (n+1) => ι)).sum_comp,
      Fintype.sum_prod_type]
    apply sum_congr rfl
    intro a _
    rw [ih M a, Finset.mul_sum]
    apply sum_congr rfl
    intro w _
    rw [Fin.prod_univ_succ (n := n+1)]
    simp only [Fin.consEquiv_apply, ← Fin.cons_snoc_eq_snoc_cons, Fin.cons_zero,
      Fin.cons_succ, Fin.succ_ne_zero, ite_false, ite_true, ite_self]

omit [Fintype ι] [DecidableEq ι] in
private theorem cyclic_snoc (i : ι) {n : ℕ} (w : Fin n → ι) (k : Fin (n+1)) :
    Fin.snoc (α := fun _ => ι) w i k = Fin.cons (α := fun _ => ι) i w (k+1) := by
  induction k using Fin.lastCases with
  | last => rw [Fin.last_add_one, Fin.snoc_last, Fin.cons_zero]
  | cast k =>
    have hc : k.castSucc + 1 = k.succ := by
      apply Fin.ext
      rw [Fin.val_add_one, ite_eq_right (Fin.castSucc_ne_last k)]
      rfl
    rw [hc, Fin.snoc_castSucc, Fin.cons_succ]

theorem trace_words (N M : Matrix ι ι R) (n : ℕ) :
    (N * M^n).trace = ∑ w : Fin (n+1) → ι, ∏ i : Fin (n+1),
      (if i = 0 then N else M) (w i) (w (i+1)) := by
  rw [Matrix.trace, ← (Fin.consEquiv (fun _ : Fin (n+1) => ι)).sum_comp,
    Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  rw [Matrix.diag_apply, path]
  simp only [Fin.consEquiv_apply, cyclic_snoc]

theorem trace_pointed (g dg : State → R) (M : Full R) (n : ℕ) :
    (diagonal dg * M * (diagonal g * M)^n).trace =
    ∑ w : Word n, pointed g dg M w := by
  rw [trace_words]
  apply sum_congr rfl
  intro w _
  apply prod_congr rfl
  intro i _
  split <;> rw [Matrix.diagonal_mul]

end Words

section Rotation

@[simp] theorem axis_rotate (j : Axis) (s : State) : axis (rotate j s) = axis s + j := by
  cases s <;> rfl

@[simp] theorem rotate_cancel (j : Axis) (s : State) : rotate (-j) (rotate j s) = s := by
  cases s <;> simp [rotate]

def normalizeEquiv (n : ℕ) : Axis × Root n ≃ Word n where
  toFun p := rotate p.1 ∘ p.2.val
  invFun w := (axis (w 0), ⟨rotate (-(axis (w 0))) ∘ w, by simp⟩)
  left_inv := by
    rintro ⟨j,w,hw⟩
    apply Prod.ext
    · simp [hw]
    · apply Subtype.ext
      funext i
      simp [hw]
  right_inv := by
    intro w
    funext i
    dsimp
    simpa only [neg_neg] using rotate_cancel (-(axis (w 0))) (w i)

theorem sum_rotate (n : ℕ) (f : Word n → S)
    (hf : ∀ j w, f (rotate j ∘ w) = f w) :
    ∑ w, f w = 3 * ∑ w : Root n, f w.val := by
  rw [← (normalizeEquiv n).sum_comp, Fintype.sum_prod_type]
  simp only [normalizeEquiv, Equiv.coe_fn_mk, hf, Finset.sum_const, Finset.card_univ,
    Axis, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]

end Rotation

theorem trace_projected (D : R →+ R) (leib : ∀ a b, D (a*b) = D a*b+a*D b)
    (g : State → R) (M : Full R) (hM : ∀ i j, D (M i j) = 0) (n : ℕ) (CT : R →+ S)
    (hCT : ∀ j (w : Word n), CT (pointed g (D ∘ g) M (rotate j ∘ w)) =
      CT (pointed g (D ∘ g) M w)) :
    CT (D (((Matrix.diagonal g * M)^(n+1)).trace)) =
    ((n+1 : ℕ) : S)*3 * ∑ w : Root n, CT (pointed g (D ∘ g) M w.val) := by
  have he : (diagonal g * M).map D = diagonal (D ∘ g) * M := by
    ext i j
    simp [diagonal_mul, leib, hM]
  rw [trace_pow_derivative D leib, he, trace_pointed, ← nsmul_eq_mul, map_nsmul, map_sum,
    nsmul_eq_mul, sum_rotate n (fun w => CT (pointed g (D ∘ g) M w)) hCT, mul_assoc]

end Turns.CycleTraceRoot
