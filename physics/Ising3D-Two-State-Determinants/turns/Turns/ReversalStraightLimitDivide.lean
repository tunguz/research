import Turns.ReversalStraightLimitOrbit

/-! # Divided polynomial rows before evaluation or residue -/
noncomputable section
namespace Turns.Reversal.Straight.Boundary
open PowerSeries
variable {A B : Type*} [CommRing A] [CommRing B]

theorem map_euler (φ : A →+* B) {N : A⟦X⟧} (h : constantCoeff N = 1) :
    PowerSeries.map φ (euler N) = euler (PowerSeries.map φ N) := by
  have hi : PowerSeries.map φ (invOfUnit N 1) = invOfUnit (PowerSeries.map φ N) 1 := by
    have h' : constantCoeff (PowerSeries.map φ N) = 1 := by
      rw [← coeff_zero_eq_constantCoeff_apply,coeff_map,coeff_zero_eq_constantCoeff_apply,h,map_one]
    apply (isUnit_iff_constantCoeff.mpr (h'.symm ▸ isUnit_one) :
      IsUnit (PowerSeries.map φ N)).mul_right_cancel
    rw [← map_mul,invOfUnit_mul _ _ h,invOfUnit_mul _ _ h',map_one]
  have hd : PowerSeries.map φ (derivative N) = derivative (PowerSeries.map φ N) := by
    ext n; simp [coeff_derivative]
  rw [euler,euler,map_mul,map_X,map_mul,hi,hd]

end Turns.Reversal.Straight.Boundary
