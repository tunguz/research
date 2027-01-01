import DefBase
import IsingI.Shell.Budget
import IsingI.Magnetic.Derivative

/-! The zero-field susceptibility bounds the response to a uniform positive field. -/

noncomputable section
namespace Ising3D.Per
open ConstructiveQFT.Model.Ising3D.ScalingLimit DSS

/-- Sum the zero-field covariance comparison over the periodic cube. -/
theorem mean_le_chi (n : ℕ) [NeZero n] (h : ℝ) (hh : 0 < h) :
    periodicMean h n ≤ h * chi n := by
  have hd (i : T n) : HasDerivAt (fun s => mean (J n) (fun _ => s) i)
      (∑ j, correlation (J n) 0 i j) 0 := by
    have he (s : ℝ) : s • (fun _ : T n => (1 : ℝ)) = (fun _ => s) := by
      ext
      simp
    have hi := IsingI.Magnetic.hasDerivAt_mean (J n) (fun _ => 1) i 0
    rw [zero_smul] at hi
    simpa only [mean_zero, mul_zero, sub_zero, one_mul, he] using hi
  have hs := ((HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => hd i)).div_const ((n : ℝ)^3)).deriv
  rw [← chi_eq n]
  simp only [periodicMean, dite_eq_right (NeZero.ne n), hs, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  simpa only [IsingI.Shell.row, Finset.mul_sum] using
    IsingI.Shell.mean_le_row (J_nonneg (n := n)) (f := fun _ => h) (fun _ => hh.le) i

end Ising3D.Per
