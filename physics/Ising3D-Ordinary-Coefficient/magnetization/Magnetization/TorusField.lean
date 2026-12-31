import Ising.PaperII.Results.Pressure.FieldSeriesAndRemainder
import Ising.PaperII.Pressure.LeeYang.Limit
import Ising.PaperII.MagneticField.Correlations.Magnetization
import Magnetization.TorusFinite

/-!
# The positive-field limit on even tori

Use the finite and infinite series proved by Li, Li, Qi and Sun. The finite
moments stabilize at every fixed order. Since the field is positive, the
two geometrically dominated series (including the differentiated one)
pass to the limit before the field tends to zero.
-/

namespace Magnetization

open Filter Topology IsingGalois Ising3D

/-- Identify the even torus with the public LLQS finite pressure. -/
theorem torusMag_eq_finitePressure (K : ℝ) (N : ℕ) :
    torusMag K N = deriv (finitePressure (2 * (N + 2)) K) := by
  have he : finitePressure (2 * (N + 2)) K = p2E_psi (2 * (N + 2)) K :=
    funext fun h => ch_finitePressure_eq _ (by omega) K h
  rw [torusMag, he]

private theorem magnetization_eq_series {y h : ℝ} (hy : y ∈ Set.Ioc (0 : ℝ) 1)
    (hh : 0 < h) :
    magnetization y =ᶠ[𝓝 h] fieldSeries (fun n => exAE_M n (couplingOf y)) := by
  rw [chP_aux_magnetization_eq y hy.1 hy.2]
  filter_upwards [Ioi_mem_nhds hh] with t ht
  exact (exAP_magnetization _ (p2F_K_nonneg y hy) t ht).2.1

private theorem abs_bulk_moment {y : ℝ} (hy : y ∈ Set.Ioc (0 : ℝ) 1) (n : ℕ) :
    |exAE_M n (couplingOf y)| ≤ 1 := by
  have hK : 0 ≤ couplingOf y := p2F_K_nonneg y hy
  rw [abs_of_nonneg (exAP_M_nonneg _ hK n)]
  exact exAP_M_le_one _ hK n

theorem magnetization_differentiableAt {y h : ℝ} (hy : y ∈ Set.Ioc (0 : ℝ) 1)
    (hh : 0 < h) : DifferentiableAt ℝ (magnetization y) h :=
  (fieldSeries_differentiableAt (abs_bulk_moment hy) hh).congr_of_eventuallyEq
    (magnetization_eq_series hy hh)

private theorem tendsto_torus_fields {y h : ℝ} (hy : y ∈ Set.Ioc (0 : ℝ) 1) (hh : 0 < h) :
    Tendsto (fun N => torusMag (couplingOf y) N h) atTop (𝓝 (magnetization y h)) ∧
      Tendsto (fun N => deriv (torusMag (couplingOf y) N) h) atTop
        (𝓝 (deriv (magnetization y) h)) := by
  have hK : 0 ≤ couplingOf y := p2F_K_nonneg y hy
  have he := magnetization_eq_series hy hh
  rw [he.eq_of_nhds, he.deriv_eq]
  simp only [torusMag_eq_series hK]
  refine tendsto_fieldSeries (abs_torus_moment hK) (abs_bulk_moment hy) ?_ hh
  intro n
  filter_upwards [eventually_ge_atTop n] with N hN
  exact p2E_mom_stable (2 * (N + 2)) _ hK n (by omega)

theorem tendsto_torusMag {y h : ℝ} (hy : y ∈ Set.Ioc (0 : ℝ) 1) (hh : 0 < h) :
    Tendsto (fun N => torusMag (couplingOf y) N h) atTop (𝓝 (magnetization y h)) :=
  (tendsto_torus_fields hy hh).1

/-- Susceptibility converges at each fixed strictly positive field. -/
theorem tendsto_torusSusceptibility {y h : ℝ} (hy : y ∈ Set.Ioc (0 : ℝ) 1) (hh : 0 < h) :
    Tendsto (fun N => deriv (torusMag (couplingOf y) N) h) atTop
      (𝓝 (deriv (magnetization y) h)) :=
  (tendsto_torus_fields hy hh).2

theorem susceptibility_bound {y h : ℝ} (hy : y ∈ Set.Ioc (0 : ℝ) 1) (hh : 0 < h) :
    h * deriv (magnetization y) h ≤ magnetization y h :=
  le_of_tendsto_of_tendsto' ((tendsto_torusSusceptibility hy hh).const_mul h)
    (tendsto_torusMag hy hh) (torusSusceptibility_bound (p2F_K_nonneg y hy) hh)

end Magnetization
