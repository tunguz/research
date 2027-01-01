import RVBase
import UniqueCFT.Limit.Unit
import NonzeroQFT.SelectionSupport
import NonzeroQFT.FreeState
import NonzeroQFT.JointMeasureRiemann

/-! A positive compact probe and its Riemann mass. -/

noncomputable section
namespace Ising3D
open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (exists_box_of_hasCompactSupport eventually_subset_box tendsto_joint_latticeRiemannSum)
open scoped Topology

/-- At fixed positive mesh, the compactly supported probe fits into every sufficiently large box. -/
theorem rv_mass_box {a : ℝ} (ha : 0 < a) {f : RealTest} (hf : HasCompactSupport (⇑f)) :
    ∀ᶠ N : ℕ in atTop, (∑ x : ↥(box N), a^3 * f (latticePoint a x.val)) = rvMass a f := by
  obtain ⟨R, hR⟩ := exists_box_of_hasCompactSupport ha (f := f) hf
  filter_upwards [eventually_subset_box (box R)] with N hN
  rw [rvMass, tsum_eq_sum (s := box N)]
  · exact Finset.sum_attach (box N) (fun x => a ^ 3 * f (latticePoint a x))
  · intro x hx
    exact mul_eq_zero_of_right _ (hR x (fun hh => hx (hN hh)))

set_option maxHeartbeats 600000 in
/-- The mass of one fixed nonnegative test has a nonzero limit at small mesh. -/
theorem rv_mass : ∃ (f : RealTest) (b : ℝ), HasCompactSupport (⇑f) ∧ (∀ x, 0 ≤ f x) ∧
    0 < b ∧ Tendsto (fun a : ℝ => rvMass a f) (𝓝[>] 0) (𝓝 b) := by
  let p : ContDiffBump (0 : Point 2) := ⟨1, 2, one_pos, one_lt_two⟩
  let f : RealTest := p.hasCompactSupport.toSchwartzMap p.contDiff
  let F : Config 2 1 → ℝ := fun x => f (x 0)
  have hc : Continuous F := f.continuous.comp (continuous_apply 0)
  have hcomp : HasCompactSupport F := p.hasCompactSupport.comp_homeomorph
    (Homeomorph.funUnique (Fin 1) (Point 2))
  refine ⟨f, ∫ x, F x, p.hasCompactSupport, p.nonneg', ?_, ?_⟩
  · have hz : 0 < F 0 := by
      change 0 < p 0
      rw [p.one_of_mem_closedBall (Metric.mem_closedBall_self p.rIn_pos.le)]
      exact one_pos
    apply (integral_pos_iff_support_of_nonneg (f := F) (fun _ => p.nonneg)
      (hc.integrable_of_hasCompactSupport hcomp)).2
    apply Measure.measure_pos_of_mem_nhds volume
    exact (continuousAt_const.eventually_lt hc.continuousAt hz).mono fun _ hx => ne_of_gt hx
  · apply UniqueCFT.tendsto_of_vanishing_mesh
    intro a ha
    have ht := tendsto_joint_latticeRiemannSum ha hc hcomp
    refine ht.congr fun j => ?_
    change (∑' z : Fin 1 → Site, a j ^ 3 * f (latticePoint (a j) (z 0))) = rvMass (a j) f
    exact (Equiv.tsum_eq (Equiv.funUnique (Fin 1) Site)
      (fun x => a j ^ 3 * f (latticePoint (a j) x)))

end Ising3D
