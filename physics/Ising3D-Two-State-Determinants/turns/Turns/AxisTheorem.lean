import Turns.AxisExact
import Turns.AxisRelabel

/-!
# Signed axis-pair theorems for the actual cubic pressure

Each of the three negative rows may choose its own sign. The matrices
for straight and reverse steps are arbitrary scalar matrices. All six
rays may use independent changes of the two internal coordinates.
-/
namespace Turns.Axis
open Walk

variable (η : Fin 3 → ℂ) (hη : ∀ i, η i = 1 ∨ η i = -1)

include hη in
theorem adjugate18 (a c : ℂ) (A B D : Pair ℂ) (μ : ℂ) :
    ¬ Through 18 μ (rule (a • 1) (c • 1)
      (signedTurns η A B D A.adjugate B.adjugate D.adjugate)) :=
  all_signs_adjugate exact18 η hη a c A B D μ

include hη in
theorem scalar18 (a c u v w x y z μ : ℂ) :
    ¬ Through 18 μ (rule (a • 1) (c • 1)
      (signedTurns η (u • 1) (v • 1) (w • 1) (x • 1) (y • 1) (z • 1))) :=
  all_signs_scalar exact18 η hη a c u v w x y z μ

theorem gauge_excluded {T : Blocks ℂ} {μ : ℂ} {N : ℕ} (h : ¬ Through N μ T)
    (P : Walk.Ray → (Mat ℂ)ˣ) : ¬ Through N μ (Walk.gauge P T) :=
  fun hg => h (hg.transfer (moment_gauge P T))

theorem no_series {T : Blocks ℂ} {μ : ℂ} {N : ℕ} (h : ¬ Through N μ T) :
    ¬ IsingIdentity μ T :=
  fun hs => h ((through_iff _ _ _).mpr (fun n _ => congrArg (PowerSeries.coeff n) hs))

end Turns.Axis
