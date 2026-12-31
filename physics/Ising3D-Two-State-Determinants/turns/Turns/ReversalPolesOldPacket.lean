import Turns.ReversalPolesOldPoly
import Turns.ReversalStraightSubstitute
import Turns.ReversalPolesRead

/-! # Reading individual coefficients from the six-variable polynomial map -/
noncomputable section
namespace Turns.Reversal.Straight.Flux
open MvPolynomial

private theorem cutIndex_injective {d b : Exp} (hc : cutIndex d = cutIndex b)
    (h₅ : b 5 = d 5) : d = b := by
  have h (j : Fin 5) : d j.castSucc = b j.castSucc := DFunLike.congr_fun hc j
  exact funext (Fin.lastCases h₅.symm h)

variable {K : Type*} [NormedField K]

private theorem polymap_monomial (d : Exp) (a : K) :
    polymap K (monomial (Finsupp.equivFunOnFinite.symm d) a) =
      PowerSeries.C (HahnSeries.single (pick 0 d 0 0)
        (ProjectionMoments.const (monomial (cutIndex d) a))) * PowerSeries.X ^ d 5 := by
  rw [monomial_eq, Finsupp.prod_pow, Fin.prod_univ_castSucc, map_mul, map_mul,
    map_prod, map_pow, polymap_C, show Fin.last 5 = 5 by rfl, polymap_last,
    ← mul_assoc]
  simp only [Finsupp.equivFunOnFinite_symm_apply_apply, map_pow (polymap K), polymap_X,
    ← map_pow PowerSeries.C, ← map_prod PowerSeries.C, ← map_mul PowerSeries.C]
  rw [monomial_eq, Finsupp.prod_pow]
  simp only [Fin.prod_univ_five, cutIndex, Finsupp.equivFunOnFinite_symm_apply_apply,
    param, scal_apply, HahnSeries.single_pow, HahnSeries.single_mul_single,
    ProjectionMoments.const, AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single,
    smul_zero, zero_add]
  have ht : d (0 : Fin 5).castSucc • (2:ℤ) + d (1 : Fin 5).castSucc • (2:ℤ) +
      d (2 : Fin 5).castSucc • (2:ℤ) + d (3 : Fin 5).castSucc • (2:ℤ) +
      d (4 : Fin 5).castSucc • (2:ℤ) = pick 0 d 0 0 := by
    change d 0 • (2:ℤ) + d 1 • (2:ℤ) + d 2 • (2:ℤ) + d 3 • (2:ℤ) + d 4 • (2:ℤ) = _
    simp only [pick, nsmul_eq_mul, Prod.fst_zero, Prod.snd_zero]
    ring
  rw [ht]

/-- Extracting the radial degree and all five parameter exponents fixes the
inner Laurent degree and recovers the original coefficient. -/
theorem polymap_coeff (f : MvPolynomial (Fin 6) K) (b : Exp) (i : ℤ) :
    peek (polymap K f) (b 5) i 0 b =
      if i = pick 0 b 0 0 then Infinity.Substitute.coeffAt f b else 0 := by
  induction f using MvPolynomial.induction_on' with
  | add p q hp hq =>
    have ha : peek (polymap K (p+q)) (b 5) i 0 b =
        peek (polymap K p) (b 5) i 0 b + peek (polymap K q) (b 5) i 0 b := by
      simp [peek]
    rw [ha, hp, hq]
    split <;> simp [Infinity.Substitute.coeffAt]
  | monomial m a =>
    obtain ⟨d, rfl⟩ := Finsupp.equivFunOnFinite.symm.surjective m
    rw [peek, polymap_monomial, PowerSeries.coeff_C_mul_X_pow,
      Infinity.Substitute.coeffAt, coeff_monomial]
    by_cases he : d = b
    · subst d
      by_cases hi : i = pick 0 b 0 0 <;>
        simp [ProjectionMoments.const, coeff_monomial, hi]
    rw [ite_eq_right (fun h => he (Finsupp.equivFunOnFinite.symm.injective h))]
    by_cases h₅ : b 5 = d 5
    · have hc : cutIndex d ≠ cutIndex b := fun h => he (cutIndex_injective h h₅)
      by_cases hi : i = pick 0 d 0 0 <;>
        simp [h₅, hi, ProjectionMoments.const, coeff_monomial, hc]
    · simp [h₅]

end Turns.Reversal.Straight.Flux
