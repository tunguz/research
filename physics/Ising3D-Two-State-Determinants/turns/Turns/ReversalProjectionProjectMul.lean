import Turns.ReversalProjectionProject

/-! # The second projective change of variables on the growth subring -/
noncomputable section
namespace Turns.Reversal.Straight.Infinity.Jet.Transform
open Finset PowerSeries
open scoped LaurentPolynomial PowerSeries

variable {K R : Type*} [CommRing K] [CommRing R] (φ : K →+* R) (x : Rˣ)

theorem lift_mul {f g : K[T;T⁻¹]} {n m : ℕ} (hf : Cut n f) (hg : Cut m g) :
    lift φ x (n+m) (f*g) = lift φ x n f * lift φ x m g := by
  conv_lhs => rw [reconstruct f,reconstruct g]
  conv_rhs => rw [reconstruct f,reconstruct g]
  rw [map_sum,map_sum,sum_mul,sum_mul,map_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [mul_sum,mul_sum,map_sum]
  refine sum_congr rfl fun j hj => ?_
  have hi' : i ≤ n := le_of_not_gt fun h => (Finsupp.mem_support_iff.mp hi) (hf i h)
  have hj' : j ≤ m := le_of_not_gt fun h => (Finsupp.mem_support_iff.mp hj) (hg j h)
  rw [AddMonoidAlgebra.single_mul_single,lift_single,lift_single,lift_single,
    map_mul,map_mul,zpow_add,Units.val_mul,
    show ((↑(n+m : ℕ):ℤ) - (i+j)).toNat =
      ((n:ℤ)-i).toNat + ((m:ℤ)-j).toNat by omega,pow_add]
  ring

theorem lift_const (n : ℕ) (a : K) :
    lift φ x n (LaurentPolynomial.C a) = C (φ a) * X^n := by
  change lift φ x n (AddMonoidAlgebra.single 0 a) = _
  rw [lift_single,zpow_zero,Units.val_one,mul_one,sub_zero,Int.toNat_natCast]

theorem lift_one (n : ℕ) : lift φ x n 1 = X^n := by
  simpa using lift_const φ x n 1

theorem lift_y : lift φ x 1 (Y K) = C x.val := by
  rw [Y,map_sub,lift_one,LaurentPolynomial.T,lift_single]
  simp [units_val]

variable (z : Fin 16 → R⟦X⟧)

def project : Jet.Ring K →+ R⟦X⟧ where
  toFun f := f.coeff.sum fun u a =>
    lift φ x (wd u) a * u.prod (fun j n => z j ^ n)
  map_zero' := by simp
  map_add' f g := by
    rw [AddMonoidAlgebra.coeff_add]
    exact Finsupp.sum_add_index' (by intro; simp) (by intros; simp only [map_add,add_mul])

theorem project_monomial (u : Index) (a : K[T;T⁻¹]) :
    project φ x z (MvPolynomial.monomial u a) =
      lift φ x (wd u) a * u.prod (fun j n => z j ^ n) := by
  change (MvPolynomial.monomial u a).coeff.sum
    (fun v b => lift φ x (wd v) b * v.prod (fun j n => z j ^ n)) = _
  exact MvPolynomial.sum_monomial_eq (by simp)

theorem project_mul {f g : Jet.Ring K} (hf : Good f) (hg : Good g) :
    project φ x z (f*g) = project φ x z f * project φ x z g := by
  conv_lhs => rw [MvPolynomial.as_sum f,MvPolynomial.as_sum g]
  conv_rhs => rw [MvPolynomial.as_sum f,MvPolynomial.as_sum g]
  rw [map_sum,map_sum,sum_mul,sum_mul,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum,mul_sum,map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [MvPolynomial.monomial_mul_monomial,project_monomial,project_monomial,project_monomial,
    wd_add,lift_mul φ x (hf _) (hg _),Finsupp.prod_pow,Finsupp.prod_pow,Finsupp.prod_pow]
  simp only [Finsupp.add_apply,pow_add,prod_mul_distrib]
  ring

end Turns.Reversal.Straight.Infinity.Jet.Transform
