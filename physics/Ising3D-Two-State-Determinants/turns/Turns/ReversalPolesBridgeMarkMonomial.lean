import Turns.ReversalPolesBridgeMark

/-! # Evaluation of a single marked phase monomial -/
noncomputable section
namespace Turns.Reversal.Straight.Flux
open PowerSeries
open scoped LaurentPolynomial
variable (K : Type*) [CommRing K]

theorem markU_val_pow (i : Fin 3) (n : ℤ) :
    (markU K i ^ n).val = HahnSeries.single n
      (AddMonoidAlgebra.single (n • ProjectionMoments.axis i) 1) := by
  cases n with
  | ofNat k =>
    change (markU K i ^ (k:ℤ)).val = _
    rw [zpow_natCast,Units.val_pow_eq_pow_val]
    change U K i ^ k = HahnSeries.single (k:ℤ)
      (AddMonoidAlgebra.single ((k:ℤ) • ProjectionMoments.axis i) 1)
    rw [U,ProjectionMoments.V,HahnSeries.single_pow,AddMonoidAlgebra.single_pow,
      one_pow,nsmul_eq_mul,mul_one,natCast_zsmul]
  | negSucc k =>
    change (markU K i ^ (-(↑(k+1:ℕ):ℤ))).val = HahnSeries.single (-(↑(k+1:ℕ):ℤ))
      (AddMonoidAlgebra.single ((-(↑(k+1:ℕ):ℤ)) • ProjectionMoments.axis i) 1)
    rw [zpow_neg, ← inv_zpow, zpow_natCast,Units.val_pow_eq_pow_val]
    change Ui K i ^ (k+1) = _
    rw [Ui,ProjectionMoments.W,HahnSeries.single_pow,AddMonoidAlgebra.single_pow,
      one_pow,nsmul_eq_mul,mul_neg_one,neg_smul,natCast_zsmul,smul_neg]

theorem x_val_pow (n : ℤ) : (x K ^ n).val = HahnSeries.single (2*n) 1 := by
  cases n with
  | ofNat k =>
    change (x K ^ (k:ℤ)).val = HahnSeries.single (2*(k:ℤ)) 1
    rw [zpow_natCast,Units.val_pow_eq_pow_val,x_val,HahnSeries.single_pow,one_pow,nsmul_eq_mul,mul_comm]
  | negSucc k =>
    change (x K ^ (-(↑(k+1:ℕ):ℤ))).val = HahnSeries.single (2*(-(↑(k+1:ℕ):ℤ))) 1
    rw [zpow_neg, ← inv_zpow, zpow_natCast,Units.val_pow_eq_pow_val,x_inv_val,HahnSeries.single_pow,
      one_pow,nsmul_eq_mul,mul_neg,mul_neg,mul_comm]

theorem markPhase_monomial (e : ProjectionMoments.Exponents) (z : ℤ) (a : K) :
    markPhase K (AddMonoidAlgebra.single e (LaurentPolynomial.C a * LaurentPolynomial.T z)) =
      HahnSeries.single (2*z+e.1+e.2.1+e.2.2)
        (AddMonoidAlgebra.single e (MvPolynomial.C a)) := by
  have h : e.1 • ProjectionMoments.axis 0 + e.2.1 • ProjectionMoments.axis 1 +
      e.2.2 • ProjectionMoments.axis 2 = e := by
    ext <;> simp [ProjectionMoments.axis]
  rw [markPhase_single,LaurentPolynomial.eval₂_C_mul_T,scal_apply,x_val_pow,
    markU_val_pow,markU_val_pow,markU_val_pow,ProjectionMoments.const]
  simp only [HahnSeries.single_mul_single,AddMonoidAlgebra.single_mul_single,
    mul_one,zero_add,h,add_assoc]

end Turns.Reversal.Straight.Flux
