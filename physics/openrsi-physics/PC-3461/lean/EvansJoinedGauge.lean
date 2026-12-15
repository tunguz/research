import EvansJoined
import EvansUnscaleGauge

/-! The displacement used to join the solutions changes only the outer
representative. At the horizon the joined response in the compact chart
has exactly the same nontrivial leading coefficient. -/
open Set Filter Topology Matrix
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
namespace PC3461.Evans

def joinedResponse (s : Rate) (a b g : Amplitude) : Geometry.Response :=
  fun t i => joinedJet s a b g (z t)⁻¹ (Fin.castAdd 10 i) / t

variable {s : Rate} {a b g : Amplitude}
  (hmatch : innerPlane s *ᵥ a + outerPlane s *ᵥ b + Junction.gauge (w s) *ᵥ g = 0)

include hmatch

theorem joinedResponse_leading (i : Fin 10) :
    Tendsto (fun t => joinedResponse s a b g t i / ingoing s t)
      (𝓝[>] (0:ℝ)) (𝓝 (innerSeed a i)) := by
  refine (innerResponse_leading s a i).congr' ?_
  filter_upwards [physical_radius_limit.eventually
    (eventually_mem_set.mpr (Ioc_mem_nhdsGT zero_lt_one))] with t ht
  rw [joinedResponse,joinedJet_inner hmatch ht.2,innerResponse]

theorem joinedResponse_no_vector (ha : a ≠ 0)
    {δ : ℝ} (hd : δ ∈ Ioc (0:ℝ) 1) (F : Geometry.Vector δ) :
    ¬ F.realizes (w s) (joinedResponse s a b g) :=
  Geometry.no_vector (bracket.1.trans_le s.property.1) ha (joinedResponse_leading hmatch) hd F

#print axioms joinedResponse_leading
#print axioms joinedResponse_no_vector
end PC3461.Evans
