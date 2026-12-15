import EvansTransverseDecay
import EvansDisplacementLaw

/-! The actual horizon and infinity planes are transverse to the gauge
plane. Equality at the match propagates along the physical ODE. The
endpoint decay eliminates the displacement, then the leading amplitudes
recover the initial data. -/
open Set Filter Topology Matrix
set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
namespace PC3461.Evans

theorem physicalSum_zero (b : Side) (s : Rate) (a : Amplitude)
    (he : ∀ y ∈ radialInterval b, physicalSum b s a y = 0) : a = 0 := by
  cases b
  · apply innerSeed_kernel
    funext i
    refine tendsto_nhds_unique (physicalSum_leading s a i)
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [radialEnd_eventually .inner] with y hy
    rw [he y hy,Pi.zero_apply,Pi.zero_apply,zero_div]
  · apply outerSeed_kernel s
    funext i
    have ht := physicalSum_infinity s a (Fin.castAdd 10 i)
    rw [Pack.flat_left] at ht
    refine tendsto_nhds_unique ht (tendsto_const_nhds.congr' ?_)
    filter_upwards [radialEnd_eventually .outer] with y hy
    rw [he y hy,Pi.zero_apply,Pi.zero_apply,mul_zero]

theorem plane_disjoint (b : Side) (s : Rate) (a g : Amplitude)
    (hj : (Pack.family b).output s *ᵥ a = Junction.gauge (w s) *ᵥ g) :
    a = 0 ∧ g = 0 := by
  have hu : 0 < w s := by linarith [(Arb.w_bounds s).1]
  have he : EqOn (physicalSum b s a) (movedJet (w s) g) (radialInterval b) := by
    refine physicalSum_unique b s a (fun _ hy => Symbol.G_moving hu hy
      (displacement_deriv (w s) g hy)) ?_
    rw [physicalSum_one,movedJet,Symbol.G_one,displacement_one,hj]
  have hg := movedJet_decay b s a g he
  refine ⟨physicalSum_zero b s a ?_,hg⟩
  intro y hy
  rw [he hy,movedJet,hg,displacement_fixed _ _ rfl,mulVec_zero]

theorem physical_transverse (b : Side) (s : Rate) : Physical (w s) ((Pack.family b).output s) := by
  intro a g hj
  refine (plane_disjoint b s a (-g) ?_).1
  rw [mulVec_neg]
  exact eq_neg_of_add_eq_zero_left hj

#print axioms physicalSum_zero
#print axioms plane_disjoint
#print axioms physical_transverse
end PC3461.Evans
