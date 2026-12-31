import Turns.ReversalStraightGrowthPhase

/-! # Laurent phase transfer of a single complete monomial -/
noncomputable section
namespace Turns.Reversal.Straight.Infinity.Jet
open PowerSeries LaurentNorm Boundary Boundary.Active ProjectionMoments
variable {K A : Type*} [CommRing K] [CommRing A]

def diffExp (m : ℕ) (u : Index) (j : Fin 3) : ℤ :=
  if j.val < m then ↑(u (vi j)) - ↑(u (zi j)) else 0

def phaseSign (A : Type*) [CommRing A] (m : ℕ) (u : Index) : Phases A :=
  AddMonoidAlgebra.single (diffExp m u 0,diffExp m u 1,diffExp m u 2) 1

theorem plus_minus (m : ℕ) (u : Index) (j : Fin 3) :
    (plusVar A m j ^ (u (vi j))) * (minusVar A m j ^ (u (zi j))) =
      phaseC A (AddMonoidAlgebra.single (diffExp m u j • ProjectionMoments.axis j) 1) := by
  rw [plusVar,minusVar,diffExp]
  split
  · rw [← map_pow,← map_pow,← map_mul,ProjectionMoments.V,ProjectionMoments.W,
      AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_pow,
      AddMonoidAlgebra.single_mul_single,one_pow,one_pow,one_mul,sub_smul,natCast_zsmul,
      natCast_zsmul,smul_neg,sub_eq_add_neg]
  · rw [one_pow,one_pow,one_mul,zero_smul]
    exact (map_one (phaseC A)).symm

theorem phase_product (m : ℕ) (u : Index) :
    (∏ j, plusVar A m j ^ (u (vi j))) * (∏ j, minusVar A m j ^ (u (zi j))) =
      phaseC A (phaseSign A m u) := by
  rw [← Finset.prod_mul_distrib,Fin.prod_univ_three,plus_minus,plus_minus,plus_minus,
    ← map_mul, ← map_mul,AddMonoidAlgebra.single_mul_single,AddMonoidAlgebra.single_mul_single,
    one_mul,one_mul,phaseSign]
  congr 2
  ext <;> simp [ProjectionMoments.axis]

theorem active_sign (m : ℕ) (u : Index) (a : A) :
    active (w A) (z A) (liftC A a * phaseSign A m u) m =
      a * (∏ j : Fin 3, if j.val < m then if u (vi j) < u (zi j) then (-1:A) else 0 else 1) := by
  rw [liftC_eq,ProjectionMoments.const,phaseSign,AddMonoidAlgebra.single_mul_single,
    zero_add,mul_one,active,project,AddMonoidAlgebra.coeff_single]
  rw [Finsupp.sum_single_index (by simp)]
  have hz (j : Fin 3) :
      (if j.val+1 ≤ m then z A else w A) (diffExp m u j) =
        (if j.val < m then if u (vi j) < u (zi j) then (-1:A) else 0 else 1) := by
    change (if j.val < m then z A else w A) _ = _
    rw [diffExp]
    split
    · rw [z,xi_eq]
      simp [sub_neg]
      split
      · rw [map_neg,← w,w_eq]
      · rw [map_zero]
    · exact w_eq _
  rw [Fin.prod_univ_three,← hz,← hz,← hz]
  simp [mul_assoc]

end Turns.Reversal.Straight.Infinity.Jet
