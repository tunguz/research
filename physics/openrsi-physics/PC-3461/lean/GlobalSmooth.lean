import GlobalSpace

/- Smoothness and realization from the normalized scalar system, with
the explicit metric tensor and a normalized integral for the twist. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 500000
set_option synthInstance.maxSize 4096
noncomputable section
namespace PC3461.Global
open AdSGeometry AdSJet
attribute [local instance] iF iF' iG iG'

local instance iT : NormedAddCommGroup (Covector →L[ℝ] Form) := inferInstance
local instance iT' : NormedSpace ℝ (Covector →L[ℝ] Form) := inferInstance
local instance iU : NormedAddCommGroup (Covector →L[ℝ] Covector →L[ℝ] Form) := inferInstance
local instance iU' : NormedSpace ℝ (Covector →L[ℝ] Covector →L[ℝ] Form) := inferInstance

variable {G P Q om : ℝ → ℝ} {K : ℝ} {x : E}

private theorem radialSmooth {F : ℝ → ℝ} (h : ContDiffOn ℝ ∞ F I) (hx : x ∈ band) :
    ContDiffAt ℝ ∞ (fun z => F (ξ z)) x :=
  (h.contDiffAt (Icc_mem_nhds hx.1 hx.2)).comp x ξ.contDiff.contDiffAt

theorem tensor_smooth (h : Model K G P Q) (hw : ContDiffOn ℝ ∞ om I) (hx : x ∈ band) :
    ContDiffAt ℝ ∞ (coeff (metricChart G P Q om)) x := by
  have hg := radialSmooth h.cg hx
  have hp := radialSmooth h.cp hx
  have hq := radialSmooth h.cq hx
  have ho := radialSmooth hw hx
  have hi : ξ x ∈ J := hx
  have pg := h.pg _ (Ioo_subset_Icc_self hi)
  have pp := h.pp _ (Ioo_subset_Icc_self hi)
  have pq := h.pq _ hi
  have ha := hq.div hg pg.ne'
  have han := (div_pos pq pg).ne'
  have hr : ContDiffAt ℝ ∞ r x := r.contDiff.contDiffAt
  have hf : ContDiffAt ℝ ∞ (fiber om) x :=
    (contDiffAt_const.add (ho.smul contDiffAt_const)).add (hr.smul contDiffAt_const)
  have tc : ContDiffAt ℝ ∞ (fun _ : E => tensor) x := contDiffAt_const
  have ht : ContDiffAt ℝ ∞ (fun y => tensor (fiber om y) (fiber om y)) x :=
    (tc.clm_apply hf).clm_apply hf
  change ContDiffAt ℝ ∞ (bilinear G P Q om) x
  exact (((hg.smul (contDiffAt_const.sub ((hr.pow 2).smul contDiffAt_const))).add
    ((ha.inv han).smul contDiffAt_const)).add (hp.smul ht)).add
      ((ha.div hp pp.ne').smul contDiffAt_const)

theorem full_model (h : Model K G P Q) (hw : ContDiffOn ℝ ∞ om I) :
    Full (modelSpace h om) := by
  intro x hx
  have cd := tensor_smooth h hw hx
  exact ⟨cd.of_le (by simp), (band_open.eventually_mem hx).mono
    (fun y hy => ⟨model_reg h _ hy,model_sym G P Q om y⟩)⟩

/-- Every normalized positive-twist scalar system has an actual chart
with all the hypotheses used in the quotient classification. -/
theorem realize (h : Model K G P Q) (hk : 0 < K) :
    ∃ om : ℝ → ℝ, om 0 = 0 ∧ Full (modelSpace h om) ∧ Twisted (modelSpace h om) := by
  obtain ⟨om,zero,cd,law⟩ := twist_exists_normalized (k := Real.sqrt K)
    h.ordered h.cg h.cp h.pg h.pp
  exact ⟨om,zero,full_model h cd,hk,cd,law⟩

#print axioms tensor_smooth
#print axioms full_model
#print axioms realize
end PC3461.Global
end
