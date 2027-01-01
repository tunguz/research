module

public import IsingI.Magnetic.Thermodynamic
import IsingI.Barrier.GKS

/-!
# Comparison along a homogeneous field

Griffiths comparison controls the uncentered pair from below. Subtracting
the product of the one-point means costs at most the square of the
thermodynamic magnetization at the upper endpoint of the field interval.
-/

@[expose] public section
namespace IsingI.Magnetic

open ConstructiveQFT.Model.Ising3D.ScalingLimit

/-- Pointwise field monotonicity passes to the supremum over free cubes. -/
theorem homogeneous_mono : MonotoneOn homogeneous (Set.Ici 0) := by
  intro t _ h _ hth
  unfold homogeneous
  refine ciSup_mono (center_bddAbove h) fun n => ?_
  unfold center
  exact DSS.mean_mono _ (Wall.J_nonneg (box n)) _ _ (fun _ => hth) _

/-- Turning on a nonnegative field can only increase the uncentered pair. -/
theorem field_pair_lower (D : Finset Site) (x y : ↥D) {t : ℝ} (ht : 0 ≤ t) :
    DSS.correlation (Wall.J D) 0 x y ≤ DSS.correlation (Wall.J D) (fun _ => t) x y := by
  refine (le_abs_self _).trans (Barrier.abs_correlation_le ?_ ?_ x y)
  · exact fun i j => (abs_of_nonneg (Wall.J_nonneg D i j)).le
  · exact fun _ => abs_zero.le.trans ht

/-- A common lower bound for the covariance on the full interval from zero to `h`. -/
theorem field_cov_lower (D : Finset Site) (x y : ↥D) {t h : ℝ} (ht : 0 ≤ t) (hth : t ≤ h) :
    DSS.correlation (Wall.J D) 0 x y - homogeneous h ^ 2 ≤
      DSS.correlation (Wall.J D) (fun _ => t) x y -
        DSS.mean (Wall.J D) (fun _ => t) x * DSS.mean (Wall.J D) (fun _ => t) y := by
  have hpos (z : ↥D) : 0 ≤ DSS.mean (Wall.J D) (fun _ => t) z :=
    DSS.mean_nonneg _ (Wall.J_nonneg D) _ (fun _ => ht) z
  have hle (z : ↥D) : DSS.mean (Wall.J D) (fun _ => t) z ≤ homogeneous h :=
    (finite_le_homogeneous ht D z).trans (homogeneous_mono ht (ht.trans hth) hth)
  rw [sq]
  exact sub_le_sub (field_pair_lower D x y ht)
    (mul_le_mul (hle x) (hle y) (hpos y) ((hpos x).trans (hle x)))

end IsingI.Magnetic

#print axioms IsingI.Magnetic.homogeneous_mono
#print axioms IsingI.Magnetic.field_pair_lower
#print axioms IsingI.Magnetic.field_cov_lower
