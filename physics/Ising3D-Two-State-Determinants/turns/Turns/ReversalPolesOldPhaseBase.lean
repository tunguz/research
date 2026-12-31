import Turns.ReversalPolesOldPoly

/-! # Phase-independent coefficients in the straight expansion

A series is quiet if only the zero Fourier mode occurs at every pair of
outer and Laurent degrees. Multiplication by such a series is diagonal
in the phase exponents.
-/
noncomputable section
namespace Turns.Reversal.Straight.Flux
open ProjectionMoments

variable {K : Type*} [CommRing K] {F G : Graded (Phase K)}

def Quiet (F : Graded (Phase K)) : Prop :=
  ∀ (j : ℕ) (i : ℤ) (e : Exponents), e ≠ 0 → ((PowerSeries.coeff j F).coeff i).coeff e = 0

theorem Quiet.coeff_mul (hf : Quiet F) (j : ℕ) (i : ℤ) (G : Phase K) (e : Exponents) :
    ((PowerSeries.coeff j F).coeff i * G).coeff e =
      ((PowerSeries.coeff j F).coeff i).coeff 0 * G.coeff e := by
  have hh : (PowerSeries.coeff j F).coeff i =
      AddMonoidAlgebra.single 0 (((PowerSeries.coeff j F).coeff i).coeff 0) := by
    apply AddMonoidAlgebra.ext
    ext1 d
    rw [AddMonoidAlgebra.coeff_single]
    by_cases hd : d = 0
    · rw [hd,Finsupp.single_eq_same]
    · rw [hf j i d hd,Finsupp.single_eq_of_ne hd]
  conv_lhs => rw [hh,AddMonoidAlgebra.coeff_single_mul_apply,neg_zero,zero_add]

theorem Quiet.add (hf : Quiet F) (hg : Quiet G) : Quiet (F + G) := by
  intro j i e he
  simp [hf j i e he,hg j i e he]

theorem Quiet.mul (hf : Quiet F) (hg : Quiet G) : Quiet (F * G) := by
  intro j i e he
  rw [PowerSeries.coeff_mul,HahnSeries.coeff_sum,AddMonoidAlgebra.coeff_sum,
    Finset.sum_apply']
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [HahnSeries.coeff_mul,AddMonoidAlgebra.coeff_sum,Finset.sum_apply']
  refine Finset.sum_eq_zero fun q _ => ?_
  rw [hf.coeff_mul,hg _ _ e he,mul_zero]

theorem quiet_single (i : ℤ) (p : MvPolynomial (Fin 5) K) :
    Quiet (PowerSeries.C (HahnSeries.single i (ProjectionMoments.const p))) := by
  intro j a e he
  rw [PowerSeries.coeff_C]
  split
  · rw [HahnSeries.coeff_single]
    split
    · rw [ProjectionMoments.const,AddMonoidAlgebra.coeff_single,Finsupp.single_eq_of_ne he]
    · simp
  · simp

theorem quiet_X : Quiet (PowerSeries.X : Graded (Phase K)) := by
  intro j a e he
  rw [PowerSeries.coeff_X]
  split
  · rw [HahnSeries.coeff_one]
    split
    · change (AddMonoidAlgebra.single 0 (1 : MvPolynomial (Fin 5) K)).coeff e = 0
      rw [AddMonoidAlgebra.coeff_single,Finsupp.single_eq_of_ne he]
    · simp
  · simp

theorem quiet_polymap (p : MvPolynomial (Fin 6) K) : Quiet (polymap K p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [polymap_C,scal_apply]
    exact quiet_single _ _
  | add f g hf hg =>
    rw [map_add]
    exact hf.add hg
  | mul_X f i hf =>
    rw [map_mul]
    refine hf.mul ?_
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [show Fin.last 5 = (5:Fin 6) from rfl,polymap_last]
      exact quiet_X
    · rw [polymap_X,param]
      exact quiet_single _ _

end Turns.Reversal.Straight.Flux
