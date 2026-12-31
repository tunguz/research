import Magnetization.Bridge
import Magnetization.Uniform
import Magnetization.RowKernel

/-! # Real inputs for the ordinary-coefficient theorem -/
open IsingGalois Polynomial
noncomputable section
namespace Magnetization

theorem exact_division (n : ℕ) (hn : 0 < n) : Cpoly n = (1-X)^n * Bpoly n := by
  obtain ⟨P,hQ,hP,_⟩ := divisibility_and_degree n hn
  rw [hP, hQ]

theorem response_at_scale (n : ℕ) (hn : 0 < n) :
    (1/2:ℝ) / Real.sqrt n ≤ response (1 / Real.sqrt n) := by
  have hh := field_mem hn
  rw [show (1/2:ℝ) / Real.sqrt n = 1 / Real.sqrt n / 2 by ring]
  exact (tanh_bounds hh.1 hh.2).1.trans (response_lower hh.1)

theorem response_at_scale_nonneg (n : ℕ) (hn : 0 < n) :
    0 ≤ response (1 / Real.sqrt n) :=
  le_trans (by positivity) (response_at_scale n hn)

end Magnetization
