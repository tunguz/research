import EvansIngoingCaps

/-! Nontrivial data on the future horizon itself, in every continuous
extension of the perturbation. The five spatial seed amplitudes can
be recovered from the spatial block at latitude μ = 1/2. -/
open Set Matrix Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2800000
noncomputable section
namespace PC3461.Evans.Future
open Symbol

theorem horizon_metric {x : Coord} (hy : x 4 = 0) (hm : x 2 ∈ Ioo (-1:ℝ) 1) :
    IsUnit (advancedMetric x) ∧ 0 < advancedMetric x 0 4 ∧ advancedMetric x 4 4 = 0 := by
  have hx : x ∈ collar := ⟨by rw [hy]; exact ⟨le_rfl,Pack.cut_pos _⟩,hm⟩
  exact ⟨advanced_unit (collar_subset hx),advanced_cross hx⟩

theorem mode_spatial (s : Rate) (q : ℝ → Fin 10 → ℝ) (x : Coord)
    (i j : Fin 4) (hi : i ≠ 0) (hj : j ≠ 0) :
    mode s q x i.castSucc j.castSucc =
      Real.exp (w s * x 0) * weight s (x 4) * X (x 4) *
        Geometry.harmonic (x 2) (q (x 4)) i j := by
  have he (l : Fin 4) (hl : l ≠ 0) (k : Fin 4) :
      frame (x 4) (x 2) k l.castSucc = Geometry.coframe 0 (x 2) k l := by
    fin_cases l <;> fin_cases k <;> first | rfl | exact (hl rfl).elim
  rw [← Geometry.harmonic_from_coframe 0 _ _ hi hj]
  simp only [mode,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Matrix.transpose_apply,
    he i hi,he j hj]

theorem right_value {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ico 0 (Pack.cut .inner))) :
    Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := by
  apply (hf (0:ℝ) ⟨le_rfl,Pack.cut_pos _⟩).mono_left
  exact nhdsWithin_le_of_mem
    (mem_of_superset (Ioo_mem_nhdsGT (Pack.cut_pos .inner)) Ioo_subset_Ico_self)

theorem spatial_seed (s : Rate) (a : Amplitude) {q : ℝ → Fin 10 → ℝ}
    (hq : ContDiffOn ℝ ∞ q (Ico 0 (Pack.cut .inner)))
    (h : ∀ y ∈ Ioo 0 (Pack.cut .inner), ∀ l : Fin 10,
      physicalSum .inner s a y (Fin.castAdd 10 l) =
        radialEnvelope .inner s y * y ^ order l * q y l) :
    Horizon.take (q 0) = Horizon.take (innerSeed a) := by
  have hl (i : Fin 10) (hi : order i = 0) : q 0 i = innerSeed a i := by
    refine tendsto_nhds_unique (right_value (contDiffOn_pi.mp hq i).continuousOn) ?_
    apply (physicalSum_leading s a i).congr'
    filter_upwards [Ioo_mem_nhdsGT (Pack.cut_pos .inner)] with y hy
    have hp := hy.1
    have hn : 0 < radialEnvelope .inner s y := by rw [radialEnvelope]; positivity
    rw [h y hy i,hi,pow_zero,mul_one,mul_div_cancel_left₀ _ hn.ne']
  funext i
  fin_cases i <;> simp only [Horizon.take]
    <;> exact hl _ (by decide)

def sectionPoint (t ψ φ y : ℝ) : Coord := ![t,ψ,1/2,φ,y]

theorem section_mem (t ψ φ : ℝ) {y : ℝ} (hy : y ∈ Ico 0 (Pack.cut .inner)) :
    sectionPoint t ψ φ y ∈ collar := by
  exact ⟨hy,show (1:ℝ)/2 ∈ Ioo (-1:ℝ) 1 from by constructor <;> norm_num⟩

theorem horizon_nonzero {s : Rate} {a B g : Amplitude} (hg : GrowingField s a B g)
    {G : Coord → Square} (hG : ∀ i j, ContinuousOn (fun x => G x i j) collar)
    (he : ∀ x ∈ collar, 0 < x 4 → pullback (chartLift s (cutoffField s a B g)) x = G x)
    (t ψ φ : ℝ) :
    ∃ i j : Fin 4, i ≠ 0 ∧ j ≠ 0 ∧
      G (sectionPoint t ψ φ 0) i.castSucc j.castSucc ≠ 0 := by
  obtain ⟨q,hq,h⟩ := radial_regular s a
  have hc : Continuous (sectionPoint t ψ φ) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [sectionPoint] <;> fun_prop
  have hm : MapsTo (sectionPoint t ψ φ) (Ico 0 (Pack.cut .inner)) collar :=
    fun _ hy => section_mem t ψ φ hy
  have h0 (i j : Idx) : G (sectionPoint t ψ φ 0) i j = mode s q (sectionPoint t ψ φ 0) i j := by
    apply tendsto_nhds_unique (right_value ((hG i j).comp hc.continuousOn hm))
    apply (right_value ((mode_smooth s hq i j).continuousOn.comp hc.continuousOn hm)).congr'
    filter_upwards [Ioo_mem_nhdsGT (Pack.cut_pos .inner)] with y hy
    have hx := section_mem t ψ φ (Ioo_subset_Ico_self hy)
    simp only [Function.comp_apply]
    rw [← he _ hx hy.1,pullback_cutoff _ _ _ _ hx hy.1,pullback_mode hg q h hx hy.1]
  by_contra! hz
  apply hg.inner_ne
  apply Geometry.seed_take_injective
  rw [← spatial_seed s a hq h]
  apply Geometry.extract
  intro i j hi hj
  have hh := hz i j hi hj
  rw [h0,mode_spatial s q _ i j hi hj] at hh
  have hp : 0 < Real.exp (w s * t) * weight s 0 * X 0 :=
    mul_pos (mul_pos (Real.exp_pos _) (weight_pos _ _)) (X_pos (by norm_num))
  exact (mul_eq_zero.mp hh).resolve_left hp.ne'

#print axioms horizon_metric
#print axioms spatial_seed
#print axioms horizon_nonzero
end PC3461.Evans.Future
