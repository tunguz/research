import MagSector

/-! In each disagreement sector, exchanging the two spins at every agreement
site leaves one full spin configuration free of interactions. -/

noncomputable section
namespace Ising3D.Per
open ConstructiveQFT.Model.Ising3D.ScalingLimit FiniteSpin
open private coverTerm coverCoeff cover_sum monomial_at from PerLift

variable {V : Type} [Fintype V] [DecidableEq V]

private def swapAgreement (d : V → Bool) (s : (V → Bool) × (V → Bool)) :
    (V → Bool) × (V → Bool) :=
  (fun x => if d x then s.1 x else s.2 x,
   fun x => if d x then s.2 x else s.1 x)

omit [Fintype V] [DecidableEq V] in
private theorem swapAgreement_involutive (d : V → Bool) :
    Function.Involutive (swapAgreement d) := by
  intro s
  apply Prod.ext <;> funext x <;> cases hd : d x <;> simp [swapAgreement, hd]

private theorem joint_weight (f : V → Fin 3 → V) (w : V → Fin 3 → Bool)
    (h : ℝ) (d : V → Bool) (s : (V → Bool) × (V → Bool)) :
    boltzmann Finset.univ (coverTerm f) (disK f w d) s.1 *
      boltzmann Finset.univ (coverTerm f) (agrK f h d) s.2 =
    boltzmann Finset.univ (coverTerm f) (coverCoeff f w h d) (swapAgreement d s).1 := by
  unfold boltzmann
  rw [← Real.exp_add, ← Finset.sum_add_distrib]
  apply congrArg Real.exp
  refine Finset.sum_congr rfl fun e _ => ?_
  rcases e with ⟨x, i⟩ | x
  · cases hd : d x <;> cases he : d (f x i) <;>
      simp [disK, agrK, coverCoeff, coverTerm, monomial_add, monomial_at,
        swapAgreement, hd, he]
  · cases hd : d x <;>
      simp [disK, agrK, coverCoeff, coverTerm, monomial_at, swapAgreement, hd]

/-- Summing the joint weights counts each two-sheet configuration once for
every possible choice of the inactive spins. -/
theorem jointZ_sum (f : V → Fin 3 → V) (w : V → Fin 3 → Bool) (h : ℝ) :
    ∑ d : V → Bool, jointZ f w h d =
      (Fintype.card (V → Bool) : ℝ) * bondZ (liftShift f w) h := by
  rw [cover_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  calc
    jointZ f w h d = ∑ s : (V → Bool) × (V → Bool),
        boltzmann Finset.univ (coverTerm f) (disK f w d) s.1 *
        boltzmann Finset.univ (coverTerm f) (agrK f h d) s.2 := by
      simp only [jointZ, sectorZ, numerator, monomial_zero, mul_one, Finset.sum_mul_sum,
        Fintype.sum_prod_type]
    _ = ∑ s : (V → Bool) × (V → Bool),
        boltzmann Finset.univ (coverTerm f) (coverCoeff f w h d) s.1 :=
      Fintype.sum_bijective _ (swapAgreement_involutive d).bijective _ _ (joint_weight f w h d)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, numerator,
        monomial_zero, mul_one, Finset.mul_sum]

end Ising3D.Per
