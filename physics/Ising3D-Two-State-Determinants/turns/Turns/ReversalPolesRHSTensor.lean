import Turns.ReversalPolesMixedRows

/-! # Two simultaneous scales in the repeated-root determinant

The outer variable marks total perturbation order. The inner variable is
the bond variable, so its square is the length-square argument of the
invariant tensor.
-/
noncomputable section
namespace Turns.ReversalMixed.RHS

open PowerSeries RepeatDegree Axis

variable {K : Type*} [Field K]

def tensor (M B ρ ℓ P E Q : K) : (Three K)⟦X⟧ :=
  let c := X * lift K ρ
  Algebraic.total (lift K M) (lift K B) (lift K M + X * lift K P) (X * lift K E)
    (X * lift K Q + c * lift K M * lift K B)
    (X * lift K ℓ * lift K (2:K)⁻¹ + c * lift K M * lift K B)
    c px pz pr

theorem tensor_one (M B ρ ℓ P E Q : K) :
    constantCoeff (tensor M B ρ ℓ P E Q) = 1 := by
  simp only [tensor, Algebraic.total, Algebraic.F, Algebraic.H, Algebraic.term,
    map_mul, map_pow, map_sub, map_add, map_one, constantCoeff_X, zero_mul, mul_zero,
    zero_pow (by decide : 2 ≠ 0), add_zero, sub_self, one_mul]
  exact sub_zero (1 : Three K)

theorem tensor_bond_one (M B ρ ℓ P E Q : K) :
    constantCoeff (transpose _ (tensor M B ρ ℓ P E Q)) = 1 := by
  erw [transpose_constant (R := AxisRing K)]
  simp only [tensor, Algebraic.total, Algebraic.F, Algebraic.H, Algebraic.term, Algebraic.crossTerm,
    px, pz, pr, map_sub, map_mul, map_add, map_C, map_one, ax_Z_constant, rem_constant,
    map_pow, constantCoeff_X, zero_pow (by decide : 2 ≠ 0), map_zero, mul_zero, zero_mul,
    add_zero, one_mul, sub_self]
  exact sub_zero (1 : (AxisRing K)⟦X⟧)

end Turns.ReversalMixed.RHS
