import Turns.ReversalProjectionTotal
import Turns.ReversalStraightTaylorExtract

/-!
# The exact coefficient identity in every positive pressure order

We retain four independent power series variables. One selects the total
grade. The other three mark the amplitude, remainder, and radial powers.
-/
noncomputable section
namespace Turns.ReversalMixed.Raw
open PowerSeries Reversal.ProjectionMoments.Pole Projection Projection.Mixed

variable {R : Type*} [CommRing R]

theorem column_at_zero (v M B P E Q : R) : column v M B P E Q 0 = 0 := by
  simp [column,normalize,Reversal.Poles.RepeatWalk.integral]

theorem extract_geom (f : Poly R) (a b c : ℕ) :
    coeff c (coeff b (coeff a (coeff (a+b+c)
      (geom X (C (C X)) (C X) (MvPolynomial.map embed f))))) =
      f.coeff (equiv (a,c,b)) := by
  rw [geom,MvPolynomial.eval₂Hom_map_hom]
  exact Reversal.Straight.Taylor.extract f a b c

variable [Algebra ℚ R] [IsDomain R] (v M B P E Q : R)

theorem trace_row (law : ScalarOver R) (hv : 2*v = 1) (n a b c : ℕ) :
    (n:R) * coeff n (complete M B P E Q a b c) =
      -6 * (column v M B P E Q n).coeff (equiv (a,c,b)) := by
  by_cases hn : n = 0
  · simp [hn,column_at_zero]
  have h := congrArg (fun f : Cube R => coeff c (coeff b (coeff a f)))
    (lift_cube M B P E Q law v hv n (a+b+c) (Nat.pos_of_ne_zero hn))
  simp only [neg_mul,PowerSeries.coeff_natCast_mul,map_neg,PowerSeries.coeff_ofNat_mul,
    extract_geom] at h
  rw [complete,slice_coeff,slice_coeff,slice_coeff,neg_mul]
  exact h

theorem trace_total (law : ScalarOver R) (hv : 2*v = 1) (a b c : ℕ) :
    -6 * normalized v M B P E Q (a,c,b) =
      total (eRow M B P E Q 0 (a,b,c)) (eRow M B P E Q 1 (a,b,c))
        (eRow M B P E Q 2 (a,b,c)) (eRow M B P E Q 3 (a,b,c)) := by
  ext1 n
  rw [coeff_thermal,trace_row v _ _ _ _ _ law hv,normalized,neg_mul,map_neg,
    PowerSeries.coeff_ofNat_mul,coeff_mk,neg_mul]

end Turns.ReversalMixed.Raw
