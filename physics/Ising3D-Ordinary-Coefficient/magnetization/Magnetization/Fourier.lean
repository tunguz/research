import Magnetization.FourierFinite
import Magnetization.FourierConnections
import Magnetization.FourierQuad
import Magnetization.FourierDecay
import Magnetization.FourierMesh

/-! # Infinite-volume Green function and infrared estimate

The torus kernel converges on the entire sequence of positive side
lengths. Gaussian domination is applied on the even sides at least four.
-/

open Ising3D Filter Topology IsingGalois
noncomputable section
namespace Magnetization.Fourier

theorem green_tendsto (x : Site) :
    Tendsto (fun L : ℕ => (green (infraEmbed (L+1) x) : ℂ)) atTop (𝓝 (D x)) := by
  simp_rw [green_embed]
  exact (mesh_limit x).comp (tendsto_add_atTop_nat 1)

theorem green_limit : GreenLimit := by
  intro x
  simp_rw [green_embed_re]
  exact Complex.continuous_re.continuousAt.tendsto.comp ((mesh_limit x).comp side_atTop)

theorem quadratic : Quadratic := by
  intro K hK h N b
  exact infrared (by unfold side; omega) (by unfold side; omega) hK h b

theorem radius (hc : Components) :
    ∃ C : ℝ, 0 < C ∧ ∀ y ∈ Set.Ioc (0 : ℝ) 1, 0 < couplingOf y →
      ∀ h : ℝ, 0 < h → ∀ R : ℕ, 0 < R →
        h * deriv (magnetization y) h ≤
          h * (1000 * (C / couplingOf y) * (R : ℝ)^2) +
          Real.sqrt (C / couplingOf y * (4 * (Real.log (Real.exp 1 * R) / R))) := by
  obtain ⟨A,hA,hd⟩ := D_decay
  exact ⟨A+1, by positivity, fun _ hy hK _ hh =>
    radius_of_green quadratic hc green_limit hA hd hy hK hh⟩

theorem response (hc : Components) : FieldEstimate := by
  obtain ⟨A,hA,hd⟩ := D_decay
  exact response_of_green quadratic hc green_limit hA hd

end Magnetization.Fourier
