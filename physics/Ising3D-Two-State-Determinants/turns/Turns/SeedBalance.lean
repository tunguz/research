import Turns.WalkTrace
import Mathlib.Tactic.Ring

/-! # Opposite initial rays on closed walks

Mark one step of an n-step walk and multiply the weight by that step's
signed increment in the chosen coordinate. Summing over marked positions
gives zero for every return. Cyclic trace symmetry makes each of the n
positions contribute equally. Thus it suffices to compute the three
positive initial rays in the scalar trace table.
-/

noncomputable section

namespace Turns.Seed

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private def balanceK (A D : Matrix ι ι (Walk.Laurent ℤ)) :
    ℕ → Matrix ι ι (Walk.Laurent ℤ)
  | 0 => 0
  | n + 1 => (balanceK A D n + A ^ n * D) * A

private theorem balanceK_trace (A D : Matrix ι ι (Walk.Laurent ℤ)) (n m : ℕ) :
    (balanceK A D n * A^m).trace = n • (D * A^(n+m)).trace := by
  induction n generalizing m with
  | zero => simp [balanceK]
  | succ n ih =>
    rw [balanceK, mul_assoc, ← pow_succ', add_mul, Matrix.trace_add, ih,
      mul_assoc, Matrix.trace_mul_comm (A ^ n), mul_assoc, ← pow_add,
      Nat.add_comm (m+1) n, Nat.add_assoc n 1 m, Nat.add_comm 1 m, succ_nsmul]

private theorem balanceK_coeff (steps : ι → Walk.Site) (W : Matrix ι ι ℤ)
    (a : Fin 3) (n : ℕ) (i j : ι) (p : Walk.Site) :
    let A : Matrix ι ι (Walk.Laurent ℤ) :=
      Matrix.of fun u v => AddMonoidAlgebra.single (steps u) (W u v)
    let D : Matrix ι ι (Walk.Laurent ℤ) :=
      Matrix.diagonal fun u => AddMonoidAlgebra.single 0 (steps u a)
    (balanceK A D n i j).coeff p = p a * ((A^n) i j).coeff p := by
  intro A D
  induction n generalizing j p with
  | zero =>
    rw [balanceK, pow_zero, Matrix.one_apply]
    by_cases h : i = j
    · by_cases hp : p = 0
      · simp [hp]
      · simp [h, AddMonoidAlgebra.one_def, Ne.symm hp]
    · simp [h]
  | succ n ih =>
    rw [balanceK, pow_succ, Matrix.mul_apply, Matrix.mul_apply, Walk.coeff_at_sum,
      Walk.coeff_at_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    have ha : A k j = AddMonoidAlgebra.single (steps k) (W k j) := rfl
    have hd : (A^n * D) i k = (A^n) i k * AddMonoidAlgebra.single 0 (steps k a) :=
      Matrix.mul_diagonal _ _ _ _
    rw [Matrix.add_apply, hd, ha, AddMonoidAlgebra.coeff_mul_single_apply,
      AddMonoidAlgebra.coeff_mul_single_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      ih, AddMonoidAlgebra.coeff_mul_single_apply]
    simp only [neg_zero, add_zero, Pi.add_apply, Pi.neg_apply]
    ring

/-- In the sum over all basepoints, every closed walk has zero net
displacement along each coordinate. Cyclicity moves each marked step
of the walk to the start, giving exactly `n` copies of this sum. -/
theorem balance (steps : ι → Walk.Site) (W : Matrix ι ι ℤ) (a : Fin 3)
    (n : ℕ) (hn : 0 < n) :
    ∑ i, steps i a * (((Matrix.of fun i j =>
      AddMonoidAlgebra.single (steps i) (W i j) : Matrix ι ι (Walk.Laurent ℤ)) ^ n)
        i i).coeff 0 = 0 := by
  let A : Matrix ι ι (Walk.Laurent ℤ) :=
    Matrix.of fun i j => AddMonoidAlgebra.single (steps i) (W i j)
  let D : Matrix ι ι (Walk.Laurent ℤ) :=
    Matrix.diagonal fun i => AddMonoidAlgebra.single 0 (steps i a)
  have ht := balanceK_trace A D n 0
  rw [pow_zero, mul_one, Nat.add_zero] at ht
  have h := congrArg (fun x : Walk.Laurent ℤ => x.coeff 0) ht
  have hz : ((balanceK A D n).trace).coeff 0 = 0 := by
    rw [Matrix.trace, Walk.coeff_at_sum]
    apply Finset.sum_eq_zero
    intro i _
    exact (balanceK_coeff steps W a n i i 0).trans (zero_mul _)
  change ((balanceK A D n).trace).coeff 0 = (n • (D * A^n).trace).coeff 0 at h
  rw [hz, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, nsmul_eq_mul] at h
  have h' := (mul_eq_zero.mp h.symm).resolve_left (Int.natCast_ne_zero.mpr hn.ne')
  unfold D at h'
  rw [Matrix.trace, Walk.coeff_at_sum] at h'
  simp only [Matrix.diag_apply, Matrix.diagonal_mul, AddMonoidAlgebra.coeff_single_mul_apply,
    neg_zero, zero_add] at h'
  exact h'

end Turns.Seed
