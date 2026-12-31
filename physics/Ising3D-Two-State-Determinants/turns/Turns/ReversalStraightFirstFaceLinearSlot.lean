import Turns.ReversalStraightFirstFaceSupport
import Turns.ReversalStraightPair

/-! # Exact isolated coefficients left by the support argument -/
noncomputable section
namespace Turns.Reversal.Straight.First.Face
open PowerSeries ProjectionMoments ProjectionMoments.Pole Turns.Projection Taylor

variable {K : Type*} [NormedField K] [CharZero K]

omit [CharZero K] in
theorem pick_C (e : Mon) (p : Vars K) : pick e (C p) = C (p.coeff e) := by
  ext1 n
  rw [pick_coeff,coeff_C,coeff_C]
  split
  · rfl
  · rfl

omit [CharZero K] in
theorem pick_var (d : Exp) (i : Fin 6) (x : Exp)
    (he : Finsupp.equivFunOnFinite.symm x = Finsupp.single i 1) :
    pick (Finsupp.equivFunOnFinite.symm d) (C (MvPolynomial.X i : Vars K)) =
      C (spike x 1 d) := by
  rw [pick_C,MvPolynomial.coeff_X,← he]
  simp only [Equiv.apply_eq_iff_eq,spike,eq_comm]

theorem first_formula (d : Exp) :
    (6 * slot K d (1,0,0) 1) * (1-X) =
      C (spike EIndex 2 d) * X^2 - C (spike pIndex 1 d) * X := by
  let f := Taylor.face K (1,0,0) 1
  let e := Finsupp.equivFunOnFinite.symm d
  have hc : C (MvPolynomial.C ((6:K)⁻¹) : Vars K) * 6 = 1 := by
    rw [← map_ofNat (C : Vars K →+* (Vars K)⟦X⟧) 6,← map_mul,← map_ofNat MvPolynomial.C 6,
      ← map_mul,inv_mul_cancel₀ (by norm_num),map_one,map_one]
  have hs : 6 * slot K d (1,0,0) 1 = pick e f := by
    rw [slot,Taylor.select,pow_zero,pow_zero,one_mul,one_mul,mul_comm,pick_times,
      map_ofNat, mul_right_comm,hc,one_mul]
  have h : f * (1-X) = C (MvPolynomial.X 1)* (2 * X^2) - C (MvPolynomial.X 0) * X := by
    have h₁ := Mixed.linear (1 : Vars K) (MvPolynomial.X 3) (MvPolynomial.X 0)
      (MvPolynomial.X 1) (MvPolynomial.X 4)
    simp [Decay.PoleGroup.factor] at h₁
    rw [show f = Mixed.row (1 : Vars K) (MvPolynomial.X 3) (MvPolynomial.X 0)
      (MvPolynomial.X 1) (MvPolynomial.X 4) 1 (1,0,0) from rfl,h₁,map_ofNat]
    ring
  have hp : Finsupp.equivFunOnFinite.symm pIndex = Finsupp.single 0 1 := by
    ext i; fin_cases i <;> simp [pIndex]
  have he : Finsupp.equivFunOnFinite.symm EIndex = Finsupp.single 1 1 := by
    ext i; fin_cases i <;> simp [EIndex]
  have h₂ : spike EIndex 2 d = spike EIndex 1 d * (2:K) := by
    rw [spike,spike]; split <;> ring
  rw [hs,pick_times,map_sub,map_one,map_X,h,map_sub,←
    show PowerSeries.map MvPolynomial.C (2 * X^2 : K⟦X⟧) = 2 * X^2 by
      rw [map_mul,map_ofNat,map_pow,map_X],
    ← pick_times,← show PowerSeries.map (MvPolynomial.C : K →+* Vars K) X = X from map_X _,
    ← pick_times]
  change pick (Finsupp.equivFunOnFinite.symm d) _ * (2 * X^2) -
    pick (Finsupp.equivFunOnFinite.symm d) _ * X = _
  rw [pick_var _ _ _ hp,pick_var _ _ _ he,h₂,map_mul,map_ofNat,mul_assoc]

theorem spike_p_ne (d : Exp) (hd : d 0 = 0) : d ≠ pIndex := by
  intro h; rw [h] at hd; contradiction

theorem spike_E_ne (d : Exp) (hd : d 1 = 0) : d ≠ EIndex := by
  intro h; rw [h] at hd; contradiction

end Turns.Reversal.Straight.First.Face
