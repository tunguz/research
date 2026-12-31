import Magnetization.FourierTests
import Magnetization.FourierQuadVar
import Magnetization.Connections
import Magnetization.TorusField

/-!
# Passing from the finite Fourier bound to the susceptibility

At fixed radius the lifted sites lie in a finite cube. Thus pointwise
convergence of the inverse kernel gives a single eventual estimate for
all possible selections of shell representatives. The term from the
constant mode is retained until after the volume limit.
-/

open Ising3D Filter Topology Finset
noncomputable section
namespace Magnetization.Fourier

/-- Every even side at least four occurs in this sequence. -/
abbrev side (N : ℕ) := 2 * (N + 2)

def GreenLimit : Prop :=
  ∀ x : Site, Tendsto (fun N : ℕ => green (infraEmbed (side N) x)) atTop (𝓝 (D x).re)

def Decay (A : ℝ) : Prop :=
  ∀ x : Site, ‖D x‖ ≤ A / (1 + ‖x‖)

def Quadratic : Prop :=
  ∀ {K : ℝ}, 0 < K → ∀ (h : ℝ) (N : ℕ) (b : InfraSite (side N) → ℝ),
    spinVar K h b ≤ K⁻¹ * (∑ x, b x * solve b x) +
      deriv (p2E_mag (side N) K) h / (side N : ℝ)^3 * (∑ x, b x)^2

/-- The finite-volume consequences of the two current identities. -/
structure Components : Prop where
  chi : ∀ {K h : ℝ}, 0 < K → 0 < h → ∀ N : ℕ,
    0 ≤ deriv (torusMag K N) h ∧ h * deriv (torusMag K N) h ≤ 1
  decompose : ∀ {K h : ℝ}, 0 < K → 0 < h → ∀ {N R : ℕ}, 4 * R < side N →
    ∃ a : CurrentData h (torusMag K N h) (deriv (torusMag K N) h) R, a.Γ = liftedCov K h N

/-- Convergence at a fixed displacement suffices even for a path selected
differently at each volume. Only finitely many displacements can occur. -/
theorem uniform_green {A : ℝ} (hl : GreenLimit) (hd : Decay A) (R : ℕ) :
    ∀ᶠ N in atTop, ∀ u ∈ cube R, ∀ v ∈ cube R,
      green (infraEmbed (side N) (u-v)) ≤ (A+1) / (1 + dist u v) := by
  refine (eventually_all_finset (cube R)).mpr fun u _ =>
    (eventually_all_finset (cube R)).mpr fun v _ => ?_
  have hb : (D (u-v)).re < (A+1) / (1 + dist u v) := by
    rw [dist_eq_norm]
    exact ((Complex.re_le_norm _).trans (hd (u-v))).trans_lt
      (div_lt_div_of_pos_right (by linarith) (by positivity))
  exact ((hl (u-v)).eventually (gt_mem_nhds hb)).mono (fun _ h => le_of_lt h)

/-- The exact constant Fourier mode, with no restriction on the sum
of the site weights, for a list of lifted sites. -/
theorem list_infrared (hi : Quadratic) {K : ℝ} (hK : 0 < K) (h : ℝ) (N : ℕ)
    {ι : Type} (s : Finset ι) (p : ι → Site) :
    (∑ i ∈ s, ∑ j ∈ s, liftedCov K h N (p i - p j)) ≤
      K⁻¹ * (∑ i ∈ s, ∑ j ∈ s, green (infraEmbed (side N) (p i - p j))) +
        (s.card : ℝ)^2 * (deriv (torusMag K N) h / (side N : ℝ)^3) := by
  have hv : spinVar K h (visits (L := side N) s p) =
      ∑ i ∈ s, ∑ j ∈ s, liftedCov K h N (p i - p j) := visits_variance K h N s p
  have hs := hi hK h N (visits s p)
  rw [hv, visits_green, visits_mass, mul_comm (_ / _) _] at hs
  rw [torusMag_eq]
  exact hs

end Magnetization.Fourier
