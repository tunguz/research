import Magnetization.FourierFiniteSpectral

/-!
# Inverting the finite torus Laplacian

The Laplacian commutes with convolution. Its product with the Green operator
in either order subtracts the spatial average. The Green operator itself
vanishes on constants and has mean-zero range.
-/

open Ising3D Finset

namespace Magnetization.Fourier

variable {L : ℕ} [NeZero L]

private theorem lap_convolution (g f : InfraSite L → ℝ) (x : InfraSite L) :
    lap (fun z => ∑ y, g (z - y) * f y) x = ∑ y, lap g (x - y) * f y := by
  simp only [lap, mul_sum, ← sum_sub_distrib, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun i _ => ?_
  rw [add_sub_right_comm x, sub_right_comm x, sub_mul, sub_mul, mul_assoc]

private theorem convolution_comm (g f : InfraSite L → ℝ) (x : InfraSite L) :
    (∑ y, g (x - y) * f y) = ∑ y, f (x - y) * g y := by
  rw [← Equiv.sum_comp (Equiv.subLeft x) (fun y => g (x - y) * f y)]
  simp only [Equiv.subLeft_apply, sub_sub_cancel, mul_comm]

/-- The Green potential solves the Poisson equation for the centered source. -/
theorem lap_solve (f : InfraSite L → ℝ) (x : InfraSite L) :
    lap (solve f) x = f x - (∑ y, f y) / Fintype.card (InfraSite L) := by
  unfold solve
  rw [lap_convolution]
  simp only [lap_green, sub_eq_zero, sub_mul, ite_mul, one_mul, zero_mul,
    sum_sub_distrib, Fintype.sum_ite_eq, one_div_mul_eq_div, ← sum_div]

/-- Applying the Green operator to a Laplacian recovers the centered potential. -/
theorem solve_lap (f : InfraSite L → ℝ) (x : InfraSite L) :
    solve (lap f) x = f x - (∑ y, f y) / Fintype.card (InfraSite L) := by
  rw [← lap_solve]
  unfold solve
  rw [convolution_comm green (lap f), ← lap_convolution]
  simp_rw [convolution_comm f green]

/-- The Green potential is normalized to have zero spatial average. -/
theorem sum_solve (f : InfraSite L → ℝ) : ∑ x, solve f x = 0 := by
  unfold solve
  rw [sum_comm]
  refine sum_eq_zero fun y _ => ?_
  have hs : (∑ x, green (x - y)) = 0 :=
    (Equiv.sum_comp (Equiv.subRight y) green).trans (sum_green L)
  rw [← sum_mul, hs, zero_mul]

/-- Every constant source is annihilated by the Green operator. -/
theorem solve_const (c : ℝ) : solve (fun _ : InfraSite L => c) = 0 := by
  funext x
  have hs : (∑ y, green (x - y)) = 0 :=
    (Equiv.sum_comp (Equiv.subLeft x) green).trans (sum_green L)
  rw [solve, ← sum_mul, hs, zero_mul, Pi.zero_apply]

/-- The Green operator is a right inverse on mean-zero sources. -/
theorem lap_solve_of_sum_eq_zero {f : InfraSite L → ℝ} (hf : ∑ y, f y = 0) :
    lap (solve f) = f := by
  funext x
  rw [lap_solve, hf, zero_div, sub_zero]

/-- The Green operator is a left inverse on mean-zero potentials. -/
theorem solve_lap_of_sum_eq_zero {f : InfraSite L → ℝ} (hf : ∑ y, f y = 0) :
    solve (lap f) = f := by
  funext x
  rw [solve_lap, hf, zero_div, sub_zero]

end Magnetization.Fourier
