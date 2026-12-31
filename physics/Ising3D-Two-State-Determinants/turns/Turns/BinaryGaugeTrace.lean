import Turns.BinaryGaugeSum
import Turns.WalkTrace

/-!
# Infinitesimal changes of basis annihilate return coefficients

A separate change of basis on each ray commutes with the Laurent displacement
factor. Its first variation on the full matrix is a commutator, whose product
with any power of the matrix has trace zero.
-/

noncomputable section
namespace Turns.Binary.Gauge

open Walk

variable {R : Type*} [CommRing R]

private def diag (G : Ray → Mat R) : Matrix State State (Walk.Laurent R) :=
  Matrix.of fun i j => if i.1 = j.1 then
    AddMonoidAlgebra.single 0 (G i.1 i.2 j.2) else 0

private def variation (G : Ray → Mat R) (T : Blocks R) : Blocks R :=
  fun u v => G u * T u v - T u v * G v

private theorem left_mul (G : Ray → Mat R) (T : Blocks R) (i j : State) :
    (diag G * Walk.symbol T) i j =
      AddMonoidAlgebra.single (step i.1) ((G i.1 * T i.1 j.1) i.2 j.2) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp [diag, Walk.symbol, ite_mul, Matrix.mul_apply, Fin.sum_univ_two,
    AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_add]

private theorem right_mul (G : Ray → Mat R) (T : Blocks R) (i j : State) :
    (Walk.symbol T * diag G) i j =
      AddMonoidAlgebra.single (step i.1) ((T i.1 j.1 * G j.1) i.2 j.2) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp [diag, Walk.symbol, mul_ite, Matrix.mul_apply, Fin.sum_univ_two,
    AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_add]

private theorem variation_symbol (G : Ray → Mat R) (T : Blocks R) :
    Walk.symbol (variation G T) = diag G * Walk.symbol T - Walk.symbol T * diag G := by
  apply Matrix.ext
  intro i j
  rw [Matrix.sub_apply, left_mul, right_mul]
  simp only [Walk.symbol, Matrix.of_apply, variation, Matrix.sub_apply, AddMonoidAlgebra.single_sub]

private theorem trace_zero (G : Ray → Mat R) (T : Blocks R) (n : ℕ) :
    (Walk.symbol (variation G T) * Walk.symbol T ^ n).trace = 0 := by
  rw [variation_symbol, sub_mul, Matrix.trace_sub, Matrix.mul_assoc, ← pow_succ',
    Matrix.trace_mul_cycle (Walk.symbol T) (diag G), ← pow_succ, Matrix.trace_mul_comm _ (diag G),
    sub_self]

private theorem variation_fixed (G : Ray → Mat R) (x : Fin 96 → R) (u v : Ray)
    (h : u = v ∨ rev u = v) : variation G (Unit.blocks x) u v = 0 := by
  by_cases huv : u = v
  · simp [variation, Unit.blocks, Walk.rule, huv]
  · simp [variation, Unit.blocks, Walk.rule, huv, h.resolve_left huv]

/-- Every logarithmic derivative row vanishes on all 23 chosen gauge
directions. Cyclicity holds in any characteristic. -/
theorem ret_tangent (x : Fin 96 → R) (n : ℕ) (k : Fin 23) :
    ∑ j, ret x n j * tangent x j k = 0 := by
  have h := congrArg (fun p : Walk.Laurent R => p.coeff 0)
    (trace_zero (basis k) (Unit.blocks x) n)
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, coeff_at_sum,
    Walk.symbol, Matrix.of_apply, AddMonoidAlgebra.coeff_single_mul_apply,
    add_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h
  rw [sum_turns] at h
  · rw [← h]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm]
    rfl
  · intro i j hij
    rw [variation_fixed _ _ _ _ hij, Matrix.zero_apply, zero_mul]

end Turns.Binary.Gauge
