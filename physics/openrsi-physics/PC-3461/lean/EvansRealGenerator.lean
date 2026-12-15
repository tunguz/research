import EvansRealDirection

/-! Build a generator from five ordinary real C¹ functions with
the Hopf periods. The only assumptions are on the open collar. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
namespace PC3461.Evans.Geometry
open Symbol

theorem step_eq (Q : ℝ → ℝ → ℝ → Profile) (t τ μ : ℝ) (v : RealChart) (r : ℝ) :
    stepProfile Q t τ μ v r = fun z =>
      translate (Q (t+(z-r)*v 4) (τ+(z-r)*v 0) (μ+(z-r)*v 2))
        (cover ((z-r)*v 1,(z-r)*v 3)) := rfl

def direction (i : Idx) : RealChart := Pi.single i 1

theorem cover_left (a : ℝ) : cover (a,0) = hopf a := by
  have h : azimuth 0 = 0 := by ext <;> simp [azimuth]
  rw [cover,h,add_zero]

theorem cover_right (a : ℝ) : cover (0,a) = azimuth a := by
  have h : hopf 0 = 0 := by ext <;> simp [hopf]
  rw [cover,h,zero_add]

theorem partial_zero (r : ℝ) : Partial (fun _ => 0) 0 r :=
  ⟨fun _ _ => 0,fun _ => rfl,Eventually.of_forall fun u _ => hasDerivAt_const u (0:ℝ),
    fun _ => continuousAt_const⟩

theorem translate_empty (a : Angles) : translate 0 a = 0 := rfl

variable {d : ℝ} {f : RealChart → ℝ}
def realComponent (hf : ContDiffOn ℝ 1 f (realPatch d)) (hp : periodicOn d f) : Components where
  val := phaseProfile hf.continuousOn hp
  D := fun i => gradProfile hf hp (direction i.castSucc)
  time := by
    intro t τ μ hm
    by_cases ht : t ∈ Ioo (0:ℝ) d
    · simpa [step_eq,direction,Pi.single_apply,translate_zero,add_sub_cancel] using
        step_deriv hf hp ht τ hm (direction 0) τ
    simp only [gradProfile,profile_out _ _ ht]
    exact partial_zero _
  psi := by
    intro t τ μ hm
    by_cases ht : t ∈ Ioo (0:ℝ) d
    · simpa [step_eq,direction,Pi.single_apply,cover_left] using
        step_deriv hf hp ht τ hm (direction 1) 0
    simp only [gradProfile,profile_out _ _ ht,translate_empty]
    exact partial_zero _
  lat := by
    intro t τ μ hm
    by_cases ht : t ∈ Ioo (0:ℝ) d
    · simpa [step_eq,direction,Pi.single_apply,translate_zero,add_sub_cancel] using
        step_deriv hf hp ht τ hm (direction 2) μ
    simp only [gradProfile,profile_out _ _ ht]
    exact partial_zero _
  phi := by
    intro t τ μ hm
    by_cases ht : t ∈ Ioo (0:ℝ) d
    · simpa [step_eq,direction,Pi.single_apply,cover_right] using
        step_deriv hf hp ht τ hm (direction 3) 0
    simp only [gradProfile,profile_out _ _ ht,translate_empty]
    exact partial_zero _

def realGenerator {X : Idx → RealChart → ℝ}
    (hf : ∀ k, ContDiffOn ℝ 1 (X k) (realPatch d)) (hp : ∀ k, periodicOn d (X k)) :
    Generator d where
  X := fun k => realComponent (hf k) (hp k)
  dX := fun k => gradProfile (hf k) (hp k) (direction 4)
  radial := by
    intro t ht τ μ hm k
    change Partial (fun z => phaseProfile (hf k).continuousOn (hp k) z τ μ) _ _
    simpa [step_eq,direction,Pi.single_apply,translate_zero,add_sub_cancel] using
      step_deriv (hf k) (hp k) ht τ hm (direction 4) t

#print axioms realComponent
#print axioms realGenerator
end PC3461.Evans.Geometry
