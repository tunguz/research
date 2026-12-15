import EvansRealProfile

/-! The derivatives descending from real coordinates give precisely
the four tangent derivatives and one radial derivative used for averaging. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
namespace PC3461.Evans.Geometry
open Symbol

variable {d : ℝ} {f : RealChart → ℝ}
variable (hf : ContDiffOn ℝ 1 f (realPatch d)) (hp : periodicOn d f)

def stepProfile (Q : ℝ → ℝ → ℝ → Profile) (t τ μ : ℝ) (v : RealChart) (r : ℝ) := fun z : ℝ =>
  translate (Q (t+(z-r)*v 4) (τ+(z-r)*v 0) (μ+(z-r)*v 2))
    (cover ((z-r)*v 1,(z-r)*v 3))

theorem translate_zero (p : Profile) : translate p (cover (0,0)) = p := by
  ext a
  simp [translate,cover,hopf,azimuth]
  exact congrArg p (zero_add a)

include hf hp in
theorem step_deriv {t : ℝ} (ht : t ∈ Ioo (0:ℝ) d)
    (τ : ℝ) {μ : ℝ} (hm : μ ∈ Ioo (-1:ℝ) 1) (v : RealChart) (r : ℝ) :
    Partial (stepProfile (phaseProfile hf.continuousOn hp) t τ μ v r)
      (gradProfile hf hp v t τ μ) r := by
  have h0 : stepProfile (gradProfile hf hp v) t τ μ v r r = gradProfile hf hp v t τ μ := by
    simp only [stepProfile,sub_self,zero_mul,add_zero,translate_zero]
  rw [← h0]
  apply partial_line hf v (fun z a => phasePoint t τ μ a + (z-r) • v)
  · intro z a
    simpa using (((hasDerivAt_id' z).sub_const r).smul_const v).const_add (phasePoint t τ μ a)
  · have h : Continuous (phasePoint t τ μ) := by
      apply continuous_pi
      intro i
      fin_cases i <;> simp only [phasePoint] <;> fun_prop
    exact (h.comp continuous_snd).add ((continuous_fst.sub continuous_const).smul continuous_const)
  have hv (x b : ℝ) : Tendsto (fun z => x+(z-r)*b) (𝓝 r) (𝓝 x) := by
    simpa using (show Continuous (fun z => x+(z-r)*b) by fun_prop).tendsto r
  filter_upwards [(hv t (v 4)).eventually (isOpen_Ioo.mem_nhds ht),
    (hv μ (v 2)).eventually (isOpen_Ioo.mem_nhds hm)] with z hz hu
  intro a
  rw [phasePoint_add]
  refine ⟨⟨hz,hu⟩,?_,?_⟩
  · change phaseProfile hf.continuousOn hp _ _ _
      (cover ((z-r)*v 1,(z-r)*v 3) + cover a) = _
    rw [add_comm (cover _),← cover_add,profile_cover _ _ hz hu]
    rfl
  change gradProfile hf hp v _ _ _ (cover ((z-r)*v 1,(z-r)*v 3) + cover a) = _
  rw [add_comm (cover _),← cover_add,grad_cover _ _ _ hz hu]
  rfl

#print axioms step_deriv
end PC3461.Evans.Geometry
