import Turns.ReversalStraightMarkEval
import Turns.ReversalStraightSubstituteMoment

/-! # Fully marked, finitely projected logarithms

The inner phases encode active variables only. Each active moment of
order r supplies ρ^(2r) x^(-r). Inactive moments are applied after the
axis exponents are added and their final signs are known.
-/
noncomputable section
namespace Turns.Reversal.Straight.Mark.Projection
open Finset
open scoped LaurentPolynomial PowerSeries

abbrev Coeff (K : Type*) [CommRing K] := ProjectionMoments.Phases K[T;T⁻¹]

variable (K : Type*) [CommRing K]

def factor (k : ℕ) : ℕ := Nat.choose 3 k * 2^k

theorem factor_values : (factor 0, factor 1, factor 2, factor 3) = (1,6,12,8) := by decide

def kernel (k : ℕ) (e : ProjectionMoments.Exponents) : K⟦X⟧ :=
  (if 1 ≤ k then ProjectionMoments.xi K e.1 else 1) *
  (if 2 ≤ k then ProjectionMoments.xi K e.2.1 else 1) *
  (if 3 ≤ k then ProjectionMoments.xi K e.2.2 else 1)

def multiplier (k r : ℕ) (e : ProjectionMoments.Exponents) : K[T;T⁻¹] :=
  LaurentPolynomial.T (-(r:ℤ)) *
    LaurentPolynomial.C ((factor k : K) * PowerSeries.coeff r (kernel K k e))

def contract (k r : ℕ) : Coeff K →+ K[T;T⁻¹] where
  toFun F := F.coeff.sum fun e a => multiplier K k r e * a
  map_zero' := by simp
  map_add' f g := by
    rw [AddMonoidAlgebra.coeff_add]
    exact Finsupp.sum_add_index' (by intros; simp) (by intros; simp [mul_add])

theorem contract_single (k r : ℕ) (e : ProjectionMoments.Exponents) (a : K[T;T⁻¹]) :
    contract K k r (AddMonoidAlgebra.single e a) = multiplier K k r e * a := by
  change (AddMonoidAlgebra.single e a).coeff.sum (fun e a => multiplier K k r e * a) = _
  rw [AddMonoidAlgebra.coeff_single,Finsupp.sum_single_index (by simp)]

def bump (r : ℕ) : Deg := (Pi.single 5 (2*r),0,0)

theorem bump_good (r : ℕ) (m : Finset (Fin 3)) :
    Good m 0 (AddMonoidAlgebra.single (bump r) (1:K)) := by
  apply Good.single
  · simp [bump,cost,weight,Pi.single_apply,wt]
  · have hw : weight (Pi.single 5 (2*r)) = 0 := by
      unfold weight
      apply sum_eq_zero
      intro i _
      by_cases hi : i = 5
      · subst i; simp [wt]
      · simp [Pi.single_eq_of_ne hi]
    simp [bump,hw]

theorem bump_bare (r : ℕ) (m : Finset (Fin 3)) :
    BareBound m 0 (AddMonoidAlgebra.single (bump r) (1:K)) := by
  apply BareBound.single
  simp [bump,bareCost]

def lift (k r : ℕ) (F : Rep (Coeff K)) : Rep K[T;T⁻¹] :=
  AddMonoidAlgebra.single (bump r) 1 * Mark.project (contract K k r) (map_zero _) F

theorem lift_good (k r : ℕ) {m : Finset (Fin 3)} {F : Rep (Coeff K)} (h : Good m 0 F) :
    Good m 0 (lift K k r F) :=
  (bump_good _ r m).prod (h.project _ (map_zero _))

theorem lift_bare (k r : ℕ) {m : Finset (Fin 3)} {F : Rep (Coeff K)} (h : BareBound m 0 F) :
    BareBound m 0 (lift K k r F) :=
  (bump_bare _ r m).left (h.project _ (map_zero _))

section Field
variable (A : Type*) [Field A]

def datum (k t : ℕ) : Data (Coeff A) where
  x := ProjectionMoments.const (LaurentPolynomial.T 1)
  t := ProjectionMoments.const (LaurentPolynomial.T (-1))
  half := ProjectionMoments.const (LaurentPolynomial.C (1/2))
  active i := decide (i.val < k)
  v i := 1-ProjectionMoments.V i
  u i := ∑ j ∈ range t, (ProjectionMoments.V i)^j
  z i := ProjectionMoments.W i

def logWeight (j : ℕ) : Coeff A :=
  ProjectionMoments.const (LaurentPolynomial.C ((-1:A)^(j+1) / (3*(j:A))))

def raw (k n t : ℕ) : Rep (Coeff A) :=
  logSum n (logWeight A) ((datum A k t).determinant n)

def row (n t : ℕ) : Rep A[T;T⁻¹] :=
  ∑ k ∈ range 4, ∑ r ∈ range n, lift A k r (raw A k n t)

theorem row_good (n t : ℕ) (m : Finset (Fin 3)) : Good m 0 (row A n t) :=
  Good.sum _ fun k _ => Good.sum _ fun r _ => lift_good _ k r
    (((datum A k t).determinant_good n m).logSum n (logWeight A))

theorem row_bare (n t : ℕ) (m : Finset (Fin 3)) (hm : m.card = 1) :
    BareBound m 0 (row A n t) :=
  BareBound.sum _ fun k _ => BareBound.sum _ fun r _ => lift_bare _ k r
    (((datum A k t).determinant_bare n m hm).logSum n (logWeight A))

end Field
end Turns.Reversal.Straight.Mark.Projection

