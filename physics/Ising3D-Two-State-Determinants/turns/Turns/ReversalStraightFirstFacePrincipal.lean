import Turns.ReversalStraightFirstFaceLinearSlot
import Turns.ReversalStraightFirstFaceSums

/-! # Exact isolated coefficients left by the support argument -/
noncomputable section
namespace Turns.Reversal.Straight.First.Face
open PowerSeries ProjectionMoments ProjectionMoments.Pole Turns.Projection Taylor

variable {K : Type*} [NormedField K] [CharZero K]

theorem qB_regular (d : Exp) (h₀ : d 0 = 0) (h₁ : d 1 = 0) (h₂ : d 2 = 0)
    (h₄ : d 4 = 1) (h₅ : d 5 = 0) (k : ℕ) (hk : 0 < k) :
    Taylor.principal K box d k = 0 := by
  have h := single_principal (K := K) d (by omega) h₂
  rw [h₅] at h
  apply h.regular _ hk
  have hf := first_formula (K := K) d
  simp only [spike,spike_p_ne d h₀,spike_E_ne d h₁,ite_false,map_zero,zero_mul,sub_zero] at hf
  have hu : IsUnit (1-X : K⟦X⟧) := isUnit_iff_constantCoeff.mpr (by simp)
  have he : 6 * slot K d (1,0,0) 1 = 0 :=
    hu.mul_right_cancel (by rw [zero_mul]; exact hf)
  rw [he]; exact Pole.Poly.zero

theorem first_at (d : Exp) (hd : d 0 + d 1 + d 4 = 1) (hℓ : d 2 = 0) (hρ : d 5 = 0) :
    Taylor.principal K box d 1 = spike EIndex 2 d - spike pIndex 1 d := by
  have h := single_principal (K := K) d hd hℓ
  rw [hρ] at h
  have he := h.leading (k:=1) (by decide)
    (Polynomial.C (spike EIndex 2 d) * Polynomial.X^2 - Polynomial.C (spike pIndex 1 d)*Polynomial.X)
    (by rw [pow_one,first_formula,Polynomial.coe_sub,Polynomial.coe_mul,Polynomial.coe_mul,
      Polynomial.coe_pow,Polynomial.coe_X,Polynomial.coe_C,Polynomial.coe_C])
  simpa using he

end Turns.Reversal.Straight.First.Face

