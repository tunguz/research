import Turns.ReversalStraightTaylorGerm
import Turns.ReversalProjectionCast
import Turns.ReversalStraightTaylorTrace

/-! # Thermal derivative of the six-coordinate logarithm -/
noncomputable section
namespace Turns.Reversal.Straight.Taylor
open PowerSeries Turns.Projection ReversalMixed
open scoped LaurentPolynomial

variable (K : Type*) [Field K] [CharZero K]

def nodal (n : ℕ) (i : Raw.Ind) : Vars K :=
  (Raw.column (MvPolynomial.C ((2:K)⁻¹)) 1
    (MvPolynomial.X 3) (MvPolynomial.X 0) (MvPolynomial.X 1)
    (MvPolynomial.X 4) n).coeff (Raw.equiv i)

theorem trace_nodal (law : Raw.ScalarOver (Vars K)) (n : ℕ) (i : Raw.Ind) :
    (n : Vars K) * coeff n (combined K i) = -6 * nodal K n i := by
  have hv : 2 * MvPolynomial.C ((2:K)⁻¹) = (1 : Vars K) := by
    rw [← map_ofNat MvPolynomial.C 2,← map_mul,mul_inv_cancel₀ (by norm_num),map_one]
  have h := Raw.trace_row _ 1 (MvPolynomial.X 3) (MvPolynomial.X 0) (MvPolynomial.X 1)
    (MvPolynomial.X 4) law hv n i.1 i.2.2 i.2.1
  rw [Raw.complete_eq] at h
  exact h

theorem log_thermal (law : Raw.ScalarOver (Vars K)) (n : ℕ) (s : Finset Raw.Ind)
    (d : Exp) :
    coeff n (X * d⁄dX (logRow K s d)) =
      - ∑ i ∈ s, (select i * nodal K n i).coeff (Finsupp.equivFunOnFinite.symm d) := by
  have hd (f : K⟦X⟧) : coeff n (X * d⁄dX f) = (n:K)*coeff n f := by
    cases n with
    | zero => simp
    | succ n => rw [coeff_succ_X_mul,coeff_derivative]; push_cast; ring
  rw [hd,logRow,map_sum,Finset.mul_sum,←Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pick_coeff,coeff_C_mul,← MvPolynomial.coeff_C_mul,map_natCast,mul_left_comm,
    trace_nodal K law]
  have hi : MvPolynomial.C ((6:K)⁻¹) * (6 : Vars K) = 1 := by
    rw [← map_ofNat MvPolynomial.C 6,← map_mul,inv_mul_cancel₀ (by norm_num),map_one]
  rw [neg_mul,mul_neg,← mul_assoc,mul_assoc (select i),hi,mul_one]
  rfl

variable (L : Type*) [NormedField L] [CharZero L]

def eLaurent (s : Finset Raw.Ind) (d : Exp) : L[T;T⁻¹] :=
  (Infinity.euler_of_laurent (logLaurent L s d)).choose

theorem eLaurent_expand (s : Finset Raw.Ind) (d : Exp) :
    Decay.expand (eLaurent L s d) = X * d⁄dX (logRow L s d) := by
  rw [← log_expand]
  exact (Infinity.euler_of_laurent _).choose_spec.1

def principal (s : Exp → Finset Raw.Ind) (d : Exp) (k : ℕ) :=
  (logLaurent L (s d) d).coeff (-(k : ℤ))

theorem eLaurent_coeff (s : Exp → Finset Raw.Ind) (d : Exp) (k : ℕ) :
    (eLaurent L (s d) d).coeff (-(↑(k+1 : ℕ) : ℤ)) =
      pole (principal L s) d k - pole (principal L s) d (k+1) :=
  (Infinity.euler_of_laurent _).choose_spec.2 k

end Turns.Reversal.Straight.Taylor
