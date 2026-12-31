import Magnetization.FourierMeshGeometry
import Magnetization.FourierMeshPartition

/-!
# Integration of Fourier mesh samples

Replacing a function by its value at the frequency of each cell gives
a step function. Its integral is the exact mesh sum times the cell volume.
Almost everywhere convergence requires continuity only away from zero.
-/

noncomputable section
namespace Magnetization.Fourier

open MeasureTheory Filter Topology

variable {E : Type*} [NormedAddCommGroup E]

def meshStep (N : ℕ) (f : Momentum → E) (k : Momentum) : E :=
  ∑ m : Fin 3 → Fin N, (meshCell N m).indicator (fun _ => f (mesh N m)) k

theorem meshStep_eq {N : ℕ} {m : Fin 3 → Fin N} {k : Momentum}
    (hk : k ∈ meshCell N m) (f : Momentum → E) : meshStep N f k = f (mesh N m) := by
  unfold meshStep
  rw [Finset.sum_eq_single m, Set.indicator_of_mem hk]
  · exact fun n _ hne => Set.indicator_of_notMem (fun hn => hne (meshCell_unique hn hk)) _
  · simp

private theorem integrableOn_meshCell_indicator (N : ℕ) (m : Fin 3 → Fin N) (c : E) :
    IntegrableOn ((meshCell N m).indicator (fun _ => c)) zone :=
  (integrableOn_const (show volume zone ≠ ⊤ from isCompact_Icc.measure_lt_top.ne)).indicator
    (meshCell_measurable N m)

theorem meshStep_integrableOn (N : ℕ) (f : Momentum → E) :
    IntegrableOn (meshStep N f) zone :=
  integrable_finsetSum _ fun m _ => integrableOn_meshCell_indicator N m (f (mesh N m))

theorem setIntegral_meshStep [NormedSpace ℝ E] [CompleteSpace E] {N : ℕ} (hN : 0 < N)
    (f : Momentum → E) :
    (∫ k in zone, meshStep N f k) = (meshWidth N)^3 • ∑ m : Fin 3 → Fin N, f (mesh N m) := by
  unfold meshStep
  rw [integral_finsetSum _ (fun m _ => integrableOn_meshCell_indicator N m (f (mesh N m))),
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [setIntegral_indicator (meshCell_measurable N m),
    Set.inter_eq_self_of_subset_right (meshCell_subset hN m), setIntegral_const,
    meshCell_volume hN m]

theorem ae_zone_ne_zero : ∀ᵐ k ∂(volume.restrict zone), k ≠ 0 := by
  rw [ae_iff]
  simp

theorem ae_meshStep_tendsto {f : Momentum → E}
    (hf : ∀ k ∈ zone, k ≠ 0 → ContinuousAt f k) :
    ∀ᵐ k ∂(volume.restrict zone), Tendsto (fun N => meshStep N f k) atTop (𝓝 (f k)) := by
  have hcells : ∀ᵐ k ∂(volume.restrict zone), ∀ N : ℕ, 0 < N →
      ∃ m : Fin 3 → Fin N, k ∈ meshCell N m := by
    exact ae_all_iff.mpr fun _ => ae_all_iff.mpr fun hN => ae_mem_meshCell hN
  have hw : Tendsto meshWidth atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [hcells, ae_zone_ne_zero, ae_restrict_mem (show MeasurableSet zone from measurableSet_Icc)]
    with k hcell hk0 hk
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp (hf k hk hk0) ε hε
  filter_upwards [eventually_gt_atTop 0, hw.eventually (gt_mem_nhds hδ)] with N hN hwN
  obtain ⟨m, hm⟩ := hcell N hN
  rw [meshStep_eq hm]
  exact hcont ((dist_mesh_le hN hm).trans_lt hwN)

end Magnetization.Fourier
