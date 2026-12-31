import Magnetization.FourierDefs

/-!
# Fourier mesh cells

The boxes partition the Brillouin zone up to its outer faces. For even
side length the frequency is the lower corner of the corresponding box.
For odd side length it is the box centre.
-/

noncomputable section
namespace Magnetization.Fourier

def meshWidth (N : ℕ) : ℝ := 2 * Real.pi / N

theorem meshWidth_pos {N : ℕ} (hN : 0 < N) : 0 < meshWidth N := by
  unfold meshWidth
  positivity

theorem meshWidth_mul (N : ℕ) (hN : 0 < N) : meshWidth N * N = 2 * Real.pi := by
  exact div_mul_cancel₀ _ (by positivity : (N : ℝ) ≠ 0)

theorem mesh_apply (N : ℕ) (m : Fin 3 → Fin N) (i : Fin 3) :
    mesh N m i = meshWidth N * ((m i).val - ((N / 2 : ℕ) : ℝ)) := by
  unfold mesh meshWidth
  ring

def meshCell (N : ℕ) (m : Fin 3 → Fin N) : Set Momentum :=
  Set.univ.pi fun i => Set.Ico (-Real.pi + meshWidth N * ((m i).val : ℝ))
    (-Real.pi + meshWidth N * (((m i).val : ℝ) + 1))

end Magnetization.Fourier
