import Turns.ReversalStraightTaylorCanon
import Turns.ReversalStraightTaylorTraceSum
import Turns.ReversalProjectionMomentsSigned

/-! # Projection in thermal and total degree, before combining the axes -/
noncomputable section
namespace Turns.Reversal.Straight.Infinity.Jet
open PowerSeries ProjectionMoments ProjectionMoments.Pole RepeatDegree
open scoped LaurentPolynomial

variable {K : Type*} [CommRing K]

abbrev Surface (K : Type*) [CommRing K] :=
  (Phases (Explicit.A (Straight.Taylor.Vars K)))⟦X⟧⟦X⟧

def mark (d : Exp) : Straight.Taylor.Mon :=
  Finsupp.equivFunOnFinite.symm ![d 0,d 1,d 2,d 3,d 4,0]

def panel (m : ℕ) (d : Exp) (n : ℕ) : Surface K →+ K where
  toFun f := ∑ i ∈ Explicit.window (Straight.Taylor.mass d),
    (coeff i.2 (test (Straight.Taylor.Vars K)⟦X⟧ m i.1.2
      (coeff i.1.1 (coeff (n + Explicit.move i) f)))).coeff (mark d)
  map_zero' := by simp
  map_add' f g := by simp only [map_add,AddMonoidAlgebra.coeff_add,
    Finsupp.add_apply,Finset.sum_add_distrib]

theorem panel_apply (m : ℕ) (d : Exp) (n : ℕ) (f : Surface K) :
    panel m d n f = ∑ i ∈ Explicit.window (Straight.Taylor.mass d),
      (coeff i.2 (test (Straight.Taylor.Vars K)⟦X⟧ m i.1.2
        (coeff i.1.1 (coeff (n + Explicit.move i) f)))).coeff (mark d) := rfl

theorem panel_ext (m : ℕ) (d : Exp) (n : ℕ) {f g : Surface K}
    (h : ∀ y, y ≤ n + Straight.Taylor.mass d → coeff y f = coeff y g) :
    panel m d n f = panel m d n g := by
  rw [panel_apply,panel_apply]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [h _ (Nat.add_le_add_left (Explicit.move_le _ _ hi) _)]

variable [Algebra ℚ K]

def straightLog (K : Type*) [CommRing K] [Algebra ℚ K] : Surface K :=
  logOf (graded (Explicit.family 1 (MvPolynomial.X 3) 1 (MvPolynomial.X 2 - 2*MvPolynomial.X 4)
    (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 4)))

theorem panel_single (m : ℕ) (d : Exp) (n : ℕ) :
    panel m d n (straightLog K) =
      (coeff n (Explicit.nonnegative (R := Straight.Taylor.Vars K)
        1 (MvPolynomial.X 3) 1 (MvPolynomial.X 2 - 2*MvPolynomial.X 4)
        (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 4)
        (Straight.Taylor.mass d) m)).coeff (mark d) := by
  rw [panel_apply,Explicit.coeff_nonnegative,MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [one_pow,one_mul,Explicit.piece,coeff_transpose,
    ProjectionMoments.Pole.projected,output,coeff_mk,coeff_transpose]
  rfl

theorem panel_full (d : Exp) (n : ℕ) :
    (∑ m ∈ Finset.range 4, (((Nat.choose 3 m * 2^m : ℕ) : K)) *
        panel m d n (straightLog K)) =
      (coeff n (Explicit.full (R := Straight.Taylor.Vars K)
        1 (MvPolynomial.X 3) 1 (MvPolynomial.X 2 - 2*MvPolynomial.X 4)
        (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 4)
        (Straight.Taylor.mass d))).coeff (mark d) := by
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,panel_single,
    Explicit.full_formula,Turns.Projection.total,map_add,PowerSeries.coeff_ofNat_mul,
    AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
  have h (a : ℕ) (P : Straight.Taylor.Vars K) :
      ((a : Straight.Taylor.Vars K) * P).coeff (mark d) = (a:K)*P.coeff (mark d) := by
    rw [← map_natCast (MvPolynomial.C (σ:=Fin 6) (R:=K)),MvPolynomial.coeff_C_mul]
  have h' (a : ℕ) [a.AtLeastTwo] (P : Straight.Taylor.Vars K) :
      (ofNat(a) * P).coeff (mark d) = ofNat(a) * P.coeff (mark d) := h a P
  norm_num [h', Nat.choose]

end Turns.Reversal.Straight.Infinity.Jet
