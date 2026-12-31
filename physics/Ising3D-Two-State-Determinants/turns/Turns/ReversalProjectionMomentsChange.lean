import Turns.ReversalProjectionMomentsHomogeneous
import Turns.ReversalPolesMixedRows

/-! # Naturality of the two sides of the signed projection law

This permits proving the universal identity over a single rational algebra
of coefficients. The maps below need not be injective. Terms lost from a
polynomial support after specialization vanish before the trace is taken.
-/
noncomputable section
namespace Turns.Projection.Jet
open PowerSeries Turns.Reversal.ProjectionMoments.Pole

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]

theorem full_map (ψ : R →+* S) (M B ρ ℓ p E q : R) (N : ℕ) :
    PowerSeries.map ψ (Explicit.full M B ρ ℓ p E q N) =
      Explicit.full (ψ M) (ψ B) (ψ ρ) (ψ ℓ) (ψ p) (ψ E) (ψ q) N := by
  simp only [Explicit.full_formula, total, map_add, map_mul, map_ofNat, origin_map]

end Turns.Projection.Jet

namespace Turns.ReversalMixed.Raw
open MvPolynomial Turns.Reversal.Poles.RepeatWalk

variable {R S : Type*} [CommRing R] [CommRing S] (ψ : R →+* S)

theorem normalize_map (n : ℕ) (f : MvPolynomial (Fin 6) R) (y : Fin 6 → Poly R) :
    MvPolynomial.map ψ (normalize n f y) =
      normalize n (MvPolynomial.map ψ f) (MvPolynomial.map ψ ∘ y) := by
  rw [normalize, normalize, map_sum]
  symm
  refine Finset.sum_subset (support_map_subset ψ f) (fun d _ hd => ?_) |>.trans ?_
  · rw [notMem_support_iff.mp hd, map_zero,zero_mul,zero_mul]
  · simp only [coeff_map, Function.comp_apply, Finsupp.prod, map_mul, map_C, map_pow, map_X,
      map_prod]

theorem chart_map (v M B p E q : R) :
    MvPolynomial.map ψ ∘ chart v M B p E q = chart (ψ v) (ψ M) (ψ B) (ψ p) (ψ E) (ψ q) := by
  funext i
  fin_cases i <;> simp [chart]

theorem col_map (v M B p E q : R) (n : ℕ) :
    MvPolynomial.map ψ (column v M B p E q n) =
      column (ψ v) (ψ M) (ψ B) (ψ p) (ψ E) (ψ q) n := by
  rw [column, column, map_mul,map_C,normalize_map,chart_map,← Polynomial.coeff_map,
    map_integral_apply]

theorem normalized_map (v M B p E q : R) (i : Ind) :
    PowerSeries.map ψ (normalized v M B p E q i) =
      normalized (ψ v) (ψ M) (ψ B) (ψ p) (ψ E) (ψ q) i := by
  ext1 n
  rw [PowerSeries.coeff_map,normalized,normalized,PowerSeries.coeff_mk,PowerSeries.coeff_mk,
    ← coeff_map,col_map]

end Turns.ReversalMixed.Raw
