import Turns.WalkSpinFour
import Turns.CubeBasis
import Turns.Orders
import Turns.SpinRank

/-!
# Reduction of a spinor pressure identity

Degree two forces the return weight to vanish. The closed-word reduction
then applies in every degree, and the explicit fourth moment fixes the
normalization of the polynomial certificate. The remaining inputs to the
conditional exclusions are the higher moment identities and the rank data.
-/

noncomputable section

namespace Turns.Spin

open Walk (IsingIdentity rule identity_iff)

theorem identity_reduction {a c b x y w μ : ℂ}
    (h : IsingIdentity μ (rule (a • (1 : Mat)) (c • (1 : Mat)) (turn b x y w))) :
    c = 0 ∧ ∃ d : ℂ, d ^ 2 = ((b + w) ^ 2 + (x - y) ^ 2) / 4 ∧
      IsingIdentity μ (reduced a ((b - w) / 2) ((x + y) / 2) d) := by
  have hc := h.scalar_reversal
  rw [hc, zero_smul] at h
  obtain ⟨d, hd, he⟩ := exists_moment_reduction a b x y w
  refine ⟨hc, d, hd, (identity_iff _ _).mpr ?_⟩
  intro n
  rw [← he]
  exact (identity_iff _ _).mp h n

end Turns.Spin

namespace Turns.SpinRank

open MvPolynomial
open Walk (moment)

/-- Evaluation point including the specialization `H = 1`. -/
def spinPoint (a m n d : ℂ) : Fin 5 → ℂ := ![a, m, n ^ 2, d ^ 2, 1]

theorem fourth_moment (a m n d : ℂ) :
    moment (Spin.reduced a m n d) 4 = 12 * aeval (spinPoint a m n d) S4 := by
  rw [mul_comm, ← div_eq_iff (by norm_num : (12 : ℂ) ≠ 0), Spin.reduced_four]
  norm_num [S4, spinPoint]

/-- Only the even degrees from six to `N` remain as moment inputs. -/
def HigherMoments (N : ℕ) (S : ℕ → Poly) : Prop :=
  ∀ (a m n d : ℂ) (k : ℕ), k ∈ orders N →
    moment (Spin.reduced a m n d) k = 12 * aeval (spinPoint a m n d) (S k)

theorem HigherMoments.realizes {N : ℕ} {S : ℕ → Poly} (h : HigherMoments N S) (a m n d : ℂ) :
    Realizes (Spin.reduced a m n d) N S (spinPoint a m n d) :=
  ⟨rfl, fourth_moment a m n d, h a m n d⟩

end Turns.SpinRank

namespace Turns.Cube

open Walk (IsingIdentity rule identity_iff)
open SpinRank (Poly Ranks14 Ranks16 HigherMoments)

variable {A C : Spin.Mat} {B : Walk.Blocks ℂ} {S : ℕ → Poly}

theorem SpinForm.reduction (hf : SpinForm A C B) {μ : ℂ} (h : IsingIdentity μ (rule A C B)) :
    ∃ a m n d, IsingIdentity μ (Spin.reduced a m n d) := by
  obtain ⟨a, c, b, x, y, w, hs⟩ := hf.matches ((identity_iff _ _).mp h)
  obtain ⟨_, d, _, hd⟩ := Spin.identity_reduction ((identity_iff _ _).mpr hs)
  exact ⟨a, (b - w) / 2, (x + y) / 2, d, hd⟩

/-- Conditional degree-14 exclusion in the original matrix basis. -/
theorem SpinForm.no_identity14 (hf : SpinForm A C B)
    (hr : Ranks14 S) (hs : HigherMoments 14 S) (μ : ℂ) :
    ¬ IsingIdentity μ (rule A C B) := by
  intro h
  obtain ⟨a, m, n, d, hm⟩ := hf.reduction h
  exact SpinRank.no_walk14 hr (hs.realizes a m n d) μ ((identity_iff _ _).mp hm)

/-- Conditional degree-16 exclusion in the original matrix basis. -/
theorem SpinForm.no_identity16 (hf : SpinForm A C B)
    (hr : Ranks16 S) (hs : HigherMoments 16 S) (μ : ℂ) :
    ¬ IsingIdentity μ (rule A C B) := by
  intro h
  obtain ⟨a, m, n, d, hm⟩ := hf.reduction h
  exact SpinRank.no_walk16 hr (hs.realizes a m n d) μ ((identity_iff _ _).mp hm)

end Turns.Cube
