import EvansCodazziPropagation
import EvansUnscaleLimit

/-! The exact radial solutions obey all five constraints, including
at the match. This restores the five rows dropped to form the determinant.
It does not assume independence of the end planes modulo gauge. -/
open Filter Set Topology Matrix
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
namespace PC3461.Evans

theorem physicalSum_annihilates (b : Side) (s : Rate) (a : Amplitude)
    {y : ℝ} (hy : y ∈ radialInterval b) :
    Symbol.constraintMatrix y (w s) *ᵥ physicalSum b s a y = 0 := by
  have hw : 0 < w s := by linarith [(Arb.w_bounds s).1]
  have : (radialEnd b).NeBot := by cases b <;> unfold radialEnd <;> infer_instance
  refine Symbol.propagate_constraints hw ?_ ?_ (fun _ h => radial_positive h) ?_
    (physicalSum b s a) (fun _ h => physicalSum_within b s a h)
    (physicalSum_constraints b s a) y hy
  · cases b
    · exact convex_Ioc _ _
    · exact convex_Ici _
  · cases b
    · exact uniqueDiffOn_Ioc _ _
    · exact uniqueDiffOn_Ici _
  · cases b
    · exact Ioc_mem_nhdsGT zero_lt_one
    · exact eventually_ge_atTop 1

theorem exact_plane_constraints (b : Side) (s : Rate) :
    Junction.fullConstraints (w s) * (Pack.family b).output s = 0 := by
  have hm : (1:ℝ) ∈ radialInterval b := by cases b <;> simp [radialInterval]
  ext i j
  have hz := physicalSum_annihilates b s (basisColumn j) hm
  rw [Symbol.codazzi_at_one,physicalSum_one,mulVec_mulVec] at hz
  simpa [mulVec,dotProduct,basisColumn] using congrFun hz i

theorem full_kernel :
    ∃ s : Rate, s.val ∈ Ioo lo hi ∧
      ∃ a b g : Amplitude, (a ≠ 0 ∨ b ≠ 0) ∧
        innerPlane s *ᵥ a + outerPlane s *ᵥ b + Junction.gauge (w s) *ᵥ g = 0 := by
  obtain ⟨σ,hσ,v,hv,hz⟩ := Pack.radial_crossing
  let s : Rate := ⟨σ,Ioo_subset_Icc_self hσ⟩
  let a := v ∘ Xcol
  let b := v ∘ Ycol
  let g := v ∘ Gcol
  have hjet : innerPlane s *ᵥ a + outerPlane s *ᵥ b + Junction.gauge (w s) *ᵥ g = 0 := by
    apply recover_jet (w s)
    · simp only [innerPlane,outerPlane,mulVec_add,mulVec_mulVec,exact_plane_constraints,
        Junction.fullConstraints_gauge,zero_mulVec,add_zero]
    · intro i
      change (innerPlane σ *ᵥ (v ∘ Xcol) + outerPlane σ *ᵥ (v ∘ Ycol) +
        Junction.gauge (w σ) *ᵥ (v ∘ Gcol)) (retain i) = 0
      rw [← split_matching]
      exact congrFun hz i
  refine ⟨s,hσ,a,b,g,?_,hjet⟩
  by_contra! h
  obtain ⟨ha,hb⟩ := h
  rw [ha,hb,mulVec_zero,mulVec_zero,zero_add,zero_add] at hjet
  have hg : g = 0 := Junction.gauge_injective _ (hjet.trans (mulVec_zero _).symm)
  apply hv
  funext i
  induction i using Fin.addCases (m := 10) (n := 5) with
  | left i =>
    induction i using Fin.addCases (m := 5) (n := 5) with
    | left i => exact congrFun ha i
    | right i => exact congrFun hb i
  | right i => exact congrFun hg i

#print axioms physicalSum_annihilates
#print axioms exact_plane_constraints
#print axioms full_kernel
end PC3461.Evans
