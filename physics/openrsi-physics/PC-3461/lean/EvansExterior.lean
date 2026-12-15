import EvansDecay
import EvansBianchi
import EvansHorizon
import EvansJunctionInfinity

/- Combine the explicit bracket, constraint propagation, normalization at the
two ends, gauge exclusion and the matching determinant. This result concerns
the physical jet intersection. Its input assumptions are deliberately visible. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Filter Topology Set Matrix
noncomputable section
namespace PC3461.Evans

/-- t = y/(y+7/5), z = 1/y. -/
def z (t : ℝ) := (5/7) * (t⁻¹ + (-1))

/-- k is the leading singular time shift in the inner solution. -/
def k (σ : ℝ) := w σ * Real.sqrt (2793/16900)

/-- Ingoing envelope of Q/t in stationary coordinates. The factor exp(k)
undoes division by p(1) in the matching columns. The two terms are
exp(k) z^(-β) exp(-kz) (1+(7/5)z), where 1+(7/5)z=1/t. -/
def ingoing (σ t : ℝ) : ℝ :=
  let β := k σ * 685 / 2184
  Real.exp (k σ) * (z t ^ (-β) * Real.exp (-(k σ) * z t) +
    (7/5) * (z t ^ (1-β) * Real.exp (-(k σ) * z t)))

def normalizable (t : ℝ) := z t ^ 2 / t

theorem ingoing_decay {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (ingoing σ) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hk : 0 < k σ := by unfold k w; positivity
  have hz : Tendsto z (𝓝[>] (0:ℝ)) atTop := by
    exact (tendsto_atTop_add_const_right _ (-1) tendsto_inv_nhdsGT_zero).const_mul_atTop
      (by norm_num : (0:ℝ) < 5/7)
  have h (a : ℝ) := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero a (k σ) hk).comp hz
  let β := k σ * 685 / 2184
  simpa only [Function.comp_def, mul_zero, add_zero] using!
    ((h (-β)).add ((h (1-β)).const_mul (7/5))).const_mul (Real.exp (k σ))

theorem normalizable_decay :
    Tendsto normalizable (𝓝[<] (1:ℝ)) (𝓝 0) := by
  have ht : Tendsto (fun x : ℝ => x) (𝓝[<] (1:ℝ)) (𝓝 1) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hz : Tendsto z (𝓝[<] (1:ℝ)) (𝓝 0) := by
    simpa [z] using! ((ht.inv₀ one_ne_zero).add_const (-1)).const_mul (5/7)
  simpa [normalizable] using! (hz.pow 2).div ht one_ne_zero

private theorem z_pos {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : 0 < z t := by
  have hv := (one_lt_inv₀ ht.1).mpr ht.2
  exact mul_pos (by norm_num) (by linarith)

theorem ingoing_ne (σ : ℝ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ingoing σ t ≠ 0 := by
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ)<1)] with t ht
  have hp := z_pos ht
  unfold ingoing
  dsimp
  positivity

theorem normalizable_ne :
    ∀ᶠ t in 𝓝[<] (1:ℝ), normalizable t ≠ 0 := by
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0:ℝ)<1)] with t ht
  exact div_ne_zero (pow_ne_zero 2 (z_pos ht).ne') ht.1.ne'

/-- The factor S on each selected projection column has weights
(4,1,1,1/4,1/4) in the unscaled horizon coordinates. -/
def innerSeed (v : Amplitude) : Fin 10 → ℝ :=
  (Horizon.P (Horizon.place ![4*v 0,v 1,v 2,v 3/4,v 4/4])).1

def outerSeed (σ : ℝ) (v : Amplitude) : Fin 10 → ℝ :=
  (Infinity.seed (w σ) v).1

theorem innerSeed_kernel (v : Amplitude) (h : innerSeed v = 0) : v = 0 := by
  have r := congrArg Horizon.take h
  rw [innerSeed,Horizon.pivot] at r
  funext i
  have hi := congrFun r i
  fin_cases i <;> simp [Horizon.take] at hi <;> exact hi

theorem outerSeed_kernel (σ : ℝ) (v : Amplitude) (h : outerSeed σ v = 0) : v = 0 := by
  funext i
  have he := Junction.tt_lift_free (w σ) v i
  change Junction.ttLift (w σ) v = 0 at h
  rw [← he,h]
  rfl

/-- Local information used at a frequency. The transport identities, Bianchi
identities and normalized limits must be proved for the actual radial solutions.
The present theorem does not derive these data from the spacetime metric. -/
structure ExteriorEnds (σ : ℝ) (X Y : Plane) where
  transport : Transport (w σ)
  inConstraints : Bianchi (𝓝[>] (0:ℝ)) (w σ) X
  outConstraints : Bianchi (𝓝[<] (1:ℝ)) (w σ) Y
  inLimit : Leading transport X (𝓝[>] (0:ℝ)) (ingoing σ) innerSeed
  outLimit : Leading transport Y (𝓝[<] (1:ℝ)) normalizable (outerSeed σ)

theorem ExteriorEnds.admissible {σ : ℝ} {X Y : Plane} (E : ExteriorEnds σ X Y)
    (hs : 0 < σ) : Admissible σ X ∧ Admissible σ Y := by
  have h0 : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo (0:ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  have h1 : ∀ᶠ t in 𝓝[<] (1:ℝ), t ∈ Ioo (0:ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
  exact ⟨⟨E.inConstraints.vanish h0,
     E.transport.physical (Or.inl rfl) (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
       h0 (ingoing_decay hs) (ingoing_ne σ) innerSeed_kernel E.inLimit⟩,
    ⟨E.outConstraints.vanish h1,
     E.transport.physical (Or.inr rfl) (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
       h1 normalizable_decay normalizable_ne (outerSeed_kernel σ) E.outLimit⟩⟩

/-- Conditional existence of full, non-gauge matching data and the time interval
for growth by exp(1). See RadialBounds and ExteriorEnds for the exact premises. -/
theorem kerr_matching {X Y : ℝ → Plane} (hr : RadialBounds X Y)
    (he : ∀ σ ∈ Ioo lo hi, ExteriorEnds σ (X σ) (Y σ)) :
    ∃ σ ∈ Ioo lo hi, 0 < σ ∧ Matched (w σ) (X σ) (Y σ) ∧
      354584/1000 < 1/σ ∧ 1/σ < 354585/1000 ∧ Real.exp (σ * (1/σ)) = Real.exp 1 := by
  have ha (σ : ℝ) (h : σ ∈ Ioo lo hi) := (he σ h).admissible (bracket.1.trans h.1)
  obtain ⟨σ, hs, hp, hm⟩ := physical_crossing hr
    (fun σ h => (ha σ h).1) (fun σ h => (ha σ h).2)
  exact ⟨σ, hs, hp, hm, time_scale hs⟩

#print axioms ingoing_decay
#print axioms normalizable_decay
#print axioms innerSeed_kernel
#print axioms outerSeed_kernel
#print axioms ExteriorEnds.admissible
#print axioms kerr_matching
end PC3461.Evans
