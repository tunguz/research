import Turns.ReversalPolesOldPhaseBase
import Turns.ReversalPolesOldSlope
import Turns.ReversalPolesBridgeMarkMonomial
import Turns.ReversalPolesRead

/-! # Separation of the lifted coefficients and the Fourier phases -/
noncomputable section
namespace Turns.Reversal.Straight.Flux
open ProjectionMoments
open scoped LaurentPolynomial

variable {K : Type*} [CommRing K]

theorem base_quiet (p : MvPolynomial (Fin 6) K) (a : K[T;T⁻¹]) (k n : ℕ)
    (h : Infinity.Jet.Cut n a) :
    Quiet (polymap K p * (PowerSeries.C (((x K)⁻¹).val ^ k) *
      Infinity.Jet.Transform.lift (scal K) (x K) n a)) := by
  apply (quiet_polymap p).mul
  intro j i e he
  obtain ⟨c,hc⟩ := lift_slope n j a h
  rw [PowerSeries.coeff_C_mul,hc,x_val_pow,x_inv_val,HahnSeries.single_pow,one_pow,
    scal_apply,HahnSeries.single_mul_single,mul_one,HahnSeries.single_mul_single,
    one_mul,HahnSeries.coeff_single]
  split
  · rw [ProjectionMoments.const,AddMonoidAlgebra.coeff_single,Finsupp.single_eq_of_ne he]
  · simp

theorem quiet_peek {F : Graded (Phase K)} (h : Quiet F) (b : Exp) (i a : ℤ)
    (e : Exponents) (G : Phase K) (j : ℕ) (c : K) (hg : G.coeff e = MvPolynomial.C c) :
    peek (F * PowerSeries.C (HahnSeries.single a G)) j i e b =
      c * peek F j (i-a) 0 b := by
  rw [peek,peek,PowerSeries.coeff_mul_C,HahnSeries.coeff_mul_single,
    h.coeff_mul,hg,mul_comm _ (MvPolynomial.C c),MvPolynomial.coeff_C_mul]

end Turns.Reversal.Straight.Flux
