import Magnetization.Fourier

/-! # The infrared estimate for any fixed finitely supported real test

Periodizing a test adds the weights of sites with the same image.
The nonconstant quadratic form converges to the lattice Green form.
The remaining term vanishes for every fixed mass at positive field.
-/

open Ising3D Filter Topology Finset IsingGalois
noncomputable section
namespace Magnetization.Fourier

theorem D_real (x : Site) : (D x).im = 0 := by
  have ht := Complex.continuous_im.continuousAt.tendsto.comp (green_tendsto x)
  simp only [Function.comp_def, Complex.ofReal_im] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

variable {L : ℕ} [NeZero L]

def periodize (s : Finset Site) (b : Site → ℝ) (x : InfraSite L) : ℝ :=
  ∑ i ∈ s, if infraEmbed L i = x then b i else 0

theorem periodize_apply (s : Finset Site) (b : Site → ℝ) (f : InfraSite L → ℝ) :
    (∑ x, periodize s b x * f x) = ∑ i ∈ s, b i * f (infraEmbed L i) := by
  simp only [periodize, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp

theorem periodize_mass (s : Finset Site) (b : Site → ℝ) :
    (∑ x : InfraSite L, periodize s b x) = ∑ i ∈ s, b i := by
  simpa using periodize_apply s b (fun _ : InfraSite L => (1 : ℝ))

theorem periodize_green (s : Finset Site) (b : Site → ℝ) :
    (∑ x : InfraSite L, periodize s b x * solve (periodize s b) x) =
      ∑ i ∈ s, b i * ∑ j ∈ s, b j * green (infraEmbed L (i - j)) := by
  rw [periodize_apply]
  refine sum_congr rfl fun i _ => congrArg (b i * ·) ?_
  simp_rw [infraEmbed_sub]
  rw [← periodize_apply s b (fun y => green (infraEmbed L i - y))]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem green_form_limit (s : Finset Site) (b : Site → ℝ) :
    Tendsto (fun N : ℕ => ∑ x : InfraSite (side N), periodize s b x * solve (periodize s b) x)
      atTop (𝓝 (∑ i ∈ s, b i * ∑ j ∈ s, b j * (D (i - j)).re)) := by
  simp_rw [periodize_green]
  exact tendsto_finsetSum _ (fun i _ =>
    (tendsto_finsetSum _ (fun j _ => (green_limit (i-j)).const_mul (b j))).const_mul (b i))

/-- Eventual upper bound in the volume limit. No positivity or
zero-total-mass assumption is needed on the test function. -/
theorem infrared_limit {y h : ℝ} (hy : y ∈ Set.Ioc (0 : ℝ) 1)
    (hK : 0 < couplingOf y) (hh : 0 < h) (s : Finset Site) (b : Site → ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, spinVar (couplingOf y) h (periodize (L := side N) s b) ≤
      (couplingOf y)⁻¹ * (∑ i ∈ s, b i * ∑ j ∈ s, b j * (D (i - j)).re) + ε := by
  have ht := ((green_form_limit s b).const_mul (couplingOf y)⁻¹).add
    (constant_mode_of_limit (tendsto_torusSusceptibility hy hh) (∑ i ∈ s, b i))
  rw [add_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))] with N hN
  refine (quadratic hK h N (periodize s b)).trans ?_
  rw [periodize_mass, mul_comm (_ / _) _, ← torusMag_eq]
  exact le_of_lt hN

end Magnetization.Fourier
