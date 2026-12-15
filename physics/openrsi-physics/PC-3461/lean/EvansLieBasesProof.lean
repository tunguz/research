import EvansLieBases
import EvansCutoffLie

/-! For arbitrary radial amplitudes V, compute the coordinate Lie
derivative with no residual gauge equation assumed. The nonzero tables
are verified at all radii, latitudes and frequencies. -/
open Finset
set_option autoImplicit false
set_option maxHeartbeats 60000000
set_option maxRecDepth 32768
noncomputable section
namespace PC3461.Evans.Symbol

private def weighted (i : Idx) (f : Function2) : Scalar :=
  (if i = 0 then Scalar.w * f.v else 0) + diff f i

private theorem weighted_val (p : Domain) (i : Idx) (f : Function2) :
    (weighted i f).val p = slope p i f := by
  by_cases hi : i = 0 <;> simp [weighted,slope,axis,hi]

private def computed (i j l : Idx) : Scalar :=
  Scalar.sum fun k =>
    (xiBasis k l).v * diff (met i j) k +
    (met k j).v * weighted i (xiBasis k l) + (met i k).v * weighted j (xiBasis k l)

private theorem verified : ∀ i j l,
    Scalar.equal ⟨2^256,24,4⟩ ((B0 i j l).v + Scalar.w * (B1 i j l).v)
      (computed i j l) = true := by decide +kernel

theorem bases_val (p : Domain) (i j l : Idx) :
    (B0 i j l).v.val p + p.w * (B1 i j l).v.val p =
      ∑ k, ((xiBasis k l).v.val p * (diff (met i j) k).val p +
        (met k j).v.val p * slope p i (xiBasis k l) +
        (met i k).v.val p * slope p j (xiBasis k l)) := by
  simpa only [computed,Scalar.val_sum,Scalar.val_add,Scalar.val_mul,Scalar.val_w,
    weighted_val] using Scalar.sound_eq (verified i j l) p

theorem extraCoef_symm (p : Domain) (i j l : Idx) :
    (extraCoef i j l).v.val p = (extraCoef j i l).v.val p := by
  rw [extraCoef_val,extraCoef_val]
  exact sum_congr rfl fun k _ => by rw [met_symm k j,met_symm i k,add_comm]

theorem B2_val (p : Domain) (i j l : Idx) :
    (B2 i j l).v.val p = (extraCoef i j l).v.val p := by
  rcases le_total i j with h|h
  · rw [B2,min_eq_left h,max_eq_right h]
  · rw [B2,min_eq_right h,max_eq_left h,extraCoef_symm p j i l]

theorem lie_eq_base (V : ℝ → Amplitude) (τ : ℝ) (p : Domain) {v : Amplitude}
    (hv : ∀ l, HasDerivAt (fun y => V y l) (v l) p.r) (i j : Idx) :
    lie V τ p i j = Real.exp (p.w*τ) * ∑ l,
      (((B0 i j l).v.val p + p.w * (B1 i j l).v.val p) * V p.r l +
        (B2 i j l).v.val p * v l) := by
  simp only [bases_val,B2_val,extraCoef_val,sum_mul,← sum_add_distrib]
  rw [sum_comm,mul_sum]
  unfold lie
  apply sum_congr rfl
  intro k _
  rw [(chart_deriv (met i j) p k).deriv,(xi_jet V τ p hv i k).deriv,
    (xi_jet V τ p hv j k).deriv,xi]
  simp only [mul_sum,sum_mul,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

#print axioms B2_val
#print axioms bases_val
#print axioms lie_eq_base
end PC3461.Evans.Symbol
