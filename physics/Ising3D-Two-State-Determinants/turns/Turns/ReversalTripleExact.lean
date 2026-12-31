import Turns.ReversalTripleCheck
import Turns.EulerDegree

/-!
# Characteristic-zero exclusion when all three deviations vanish

We keep both turning parameters free, including the locus of zero turn
trace. Introducing the variable Y for the square of the temperature scale
makes each row homogeneous. The elimination identity forces the fourth
row to vanish, contradicting the pressure equation.
-/

noncomputable section
namespace Turns.ReversalTriple.Exact

open MvPolynomial

variable {K : Type*} [Field K] [CharZero K]

private theorem unused (n : ℕ) (hn : n ∈ orders) : ∀ t ∈ L n, t.1 .z = 0 := by
  have h : orders.all (fun k => (L k).all (fun t => t.1 .z == 0)) := by decide +kernel
  intro t ht
  exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp h n hn) t ht)

theorem row_eq (x U V Y : K) (n : ℕ) (hn : n ∈ orders) :
    aeval (point x U V Y) (Sparse.ev (L n)) = row x U V n := by
  unfold row
  have h := unused n hn
  generalize L n = P at h ⊢
  induction P with
  | nil => simp [Sparse.ev]
  | cons t r ih =>
    have ht := h t (by simp)
    have hr := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    rw [Sparse.ev, map_add, map_add, hr]
    simp [Sparse.evTerm, point, ht]

theorem fourth_zero {x U V Y : K} (he : ∀ n ∈ higher,
    row x U V n = (Pressure.z n : K) * Y ^ (n/2-2) * row x U V 4) :
    row x U V 4 = 0 := by
  let φ := (aeval (point x U V Y) : Axis.Poly →ₐ[ℚ] K)
  have hker : Ideal.span {f | ∃ n ∈ higher, f = Sparse.ev (G n)} ≤ RingHom.ker φ := by
    apply Ideal.span_le.mpr
    rintro f ⟨n, hn, rfl⟩
    apply RingHom.mem_ker.mpr
    change aeval (point x U V Y) (Sparse.ev (G n)) = 0
    have hno : n ∈ orders := List.mem_cons_of_mem _ hn
    have hn' : n ≤ 12 := by
      simp only [higher, List.mem_cons, List.not_mem_nil, or_false] at hn
      omega
    rw [generator, map_sub, map_mul, map_mul, map_intCast, map_pow, aeval_X,
      row_eq _ _ _ _ n hno, show C4 = L 4 from rfl, row_eq _ _ _ _ 4 (by decide),
      ← Euler.z_table_le_twelve _ hn', he n hn, point, sub_self]
  have h := RingHom.mem_ker.mp (hker certificate)
  change aeval (point x U V Y) (Sparse.ev C4 ^ exponent) = 0 at h
  rw [map_pow, show C4 = L 4 from rfl, row_eq _ _ _ _ 4 (by decide)] at h
  exact eq_zero_of_pow_eq_zero h

theorem no_match {x U V Q s : K} (hQ : Q ≠ 0) (hs : s ≠ 0)
    (he : ∀ n ∈ orders, row x U V n = Q * (Pressure.z n : K) * s ^ n) : False := by
  have h4 : row x U V 4 = Q * s ^ 4 := by
    rw [he 4 (by decide), Euler.z_table_le_twelve 4 (by decide), Residue.pressure,
      Int.cast_one, mul_one]
  have hz : row x U V 4 = 0 := by
    refine fourth_zero (Y := s^2) ?_
    intro n hn
    rw [he n (List.mem_cons_of_mem _ hn), h4, ← pow_mul]
    have hsum : 2*(n/2-2) + 4 = n := by
      simp only [higher, List.mem_cons, List.not_mem_nil, or_false] at hn
      omega
    conv_lhs => rhs; rw [← hsum, pow_add]
    ring
  exact (mul_ne_zero hQ (pow_ne_zero _ hs)) (h4.symm.trans hz)

end Turns.ReversalTriple.Exact
