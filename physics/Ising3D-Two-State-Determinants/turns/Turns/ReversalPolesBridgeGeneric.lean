import Turns.ReversalPolesFlux
import Turns.ReversalProjectionProjectChart

/-! # The finite logarithm commutes with projection on the growth subring -/
noncomputable section
namespace Turns.Reversal.Straight.Infinity.Jet.Transform

open PowerSeries Tensor
open scoped LaurentPolynomial

variable {K A : Type*} [CommRing K] [Algebra ℚ K] [CommRing A] [Algebra ℚ A]
  (φ : K →+* LaurentSeries A) (r : (LaurentSeries A)ˣ)
  (z : Fin 16 → Flux.Graded A)

theorem project_rat (c : ℚ) :
    project φ r z (MvPolynomial.C (LaurentPolynomial.C (algebraMap ℚ K c))) =
      algebraMap ℚ (Flux.Graded A) c := by
  rw [project_C,lift_const,pow_zero,mul_one, RingHom.map_rat_algebraMap,
     PowerSeries.algebraMap_apply]

theorem project_logarithm (m N : ℕ) :
    project φ r z (logarithm K m N) =
      Flux.logN N (project φ r z (adjusted K m N)) := by
  rw [logarithm,Flux.logN,map_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [project_mul _ _ _ (Good.c (Cut.const _)) ((Good.one.sub (Good.adjusted m N)).pow _),
      project_rat,project_pow _ _ _ (Good.one.sub (Good.adjusted m N)),map_sub,project_one]

theorem project_log_chart (D e V B q h : LaurentSeries A)
    (W U Ui : Fin 3 → LaurentSeries A) (hh : 2*h = 1) (m N : ℕ) :
    project φ r (chart r D e V B q h W U Ui) (logarithm K m N) =
      Flux.logN N (Adjust.det (second r D e V B q h) (phase r W U Ui m N 0)
        (phase r W U Ui m N 1) (phase r W U Ui m N 2)) := by
  rw [project_logarithm,project_adjusted _ _ _ _ _ _ _ _ _ _ _ hh]

end Turns.Reversal.Straight.Infinity.Jet.Transform
