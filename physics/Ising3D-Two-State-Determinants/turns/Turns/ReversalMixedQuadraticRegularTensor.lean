import Turns.ReversalMixedQuadraticRegular
import Turns.ReversalMixedQuadraticFactorBase

/-!
# Removing both active variables before clearing the regular factor

The numerator is allowed to depend on all phases as long as its total
negative degree is at most two. Its other coefficients may range over
an arbitrary commutative ring.
-/
noncomputable section
namespace Turns.Reversal.ProjectionMoments.Pole.Explicit.Quadratic
open PowerSeries RepeatDegree Quad
open scoped Polynomial

variable {R : Type*} [CommRing R]
variable {f Z H G U W : Double (A R)}

private theorem coeff_vv (a : Double (A R)) (i : Fin 3) (n : ℕ) :
    coeff n (transpose _ (a * VV i)) =
      coeff n (transpose _ a) * C (V i) := by
  rw [map_mul,VV,transpose_C,map_C,coeff_mul_C]

private theorem bound_neg_mul (hf : ∀ n, Bound 2 (coeff n (transpose _ f)))
    (hg : admissible G) (n : ℕ) :
    Bound 2 (coeff n (transpose _ (-(f*G)))) := by
  rw [map_neg,map_neg,map_mul]
  intro j
  rw [map_neg]
  exact (coeff_bound_mul hf hg.2 n j).neg

private theorem clean_square (hf : ∀ n, Bound 2 (coeff n (transpose _ f)))
    (hp : Poly (f * Z^2))
    (he : Z = H * G + VV 0 * U + VV 1 * W)
    (hh : admissible H) (hg : admissible G) (hu : admissible U) (hw : admissible W)
    (n : ℕ) :
    Clean (coeff n (transpose _ (f * H^2) * transpose _ G ^ 2)) := by
  let L := H * G + Z
  have hl : admissible L := by
    unfold L
    rw [he]
    have h := hh.mul hg
    exact h.add ((h.add ((admissible.phase 0).mul hu)).add ((admissible.phase 1).mul hw))
  refine ⟨coeff n (transpose _ (-(f*(L*U)))), coeff n (transpose _ (-(f*(L*W)))),
    bound_neg_mul hf (hl.mul hu) n, bound_neg_mul hf (hl.mul hw) n, ?_⟩
  rw [← coeff_vv,← coeff_vv,← map_pow,← map_mul,← map_sub,← map_sub,← map_sub,← map_sub]
  have hs : f * H ^ 2 * G ^ 2 - -(f * (L * U)) * VV 0 - -(f * (L * W)) * VV 1 = f * Z^2 := by
    unfold L
    rw [he]
    ring
  rw [hs]
  exact hp.slice _

theorem localized_tensor {d : R⟦X⟧[X]}
    (hf : ∀ n, Bound 2 (coeff n (transpose _ f)))
    (hp : Poly (f * Z^2))
    (he : Z = H * G + VV 0 * U + VV 1 * W)
    (hh : admissible H) (hg : admissible G) (hu : admissible U) (hw : admissible W)
    (hn : Near 2 (PowerSeries.map constantCoeff G) (d : R⟦X⟧⟦X⟧)) (n r : ℕ) :
    Decay.Localized d (output 2 r (coeff n (transpose _ (f * H^2)))) := by
  refine localized ?_ hg.2 hg.1.slice ?_ (clean_square hf hp he hh hg hu hw) n r
  · rw [map_mul,pow_two,map_mul]
    exact coeff_bound_mul hf (coeff_bound_mul hh.2 hh.2)
  · rwa [coeff_zero_eq_constantCoeff_apply,transpose_constant]

end Turns.Reversal.ProjectionMoments.Pole.Explicit.Quadratic
