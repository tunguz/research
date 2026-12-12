import NormalStage

/- The geodesic equation as a smooth map of the initial tangent
and acceleration path. At the zero solution its derivative is
the identity, since acceleration is quadratic in velocity. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1850000
noncomputable section
namespace PC3461.Geodesic
open PC3461.Action

structure Spray where
  U : Set T
  opened : IsOpen U
  zero : 0 ∈ U
  force : T × T → T
  smooth : ∀ x ∈ U, ∀ v, ContDiffAt ℝ ∞ force (x,v)
  quadratic : ∀ (x v : T) (s : ℝ), force (x,s • v) = s^2 • force (x,v)

namespace Spray
variable (a : Spray)

def domain := a.U ×ˢ (univ : Set T)
def ok (x : Stage) := state x ∈ paths a.domain
def reaction (x : Stage) := post a.force (state x)
def equation (x : Stage) := x - ((0:T),a.reaction x)

theorem dom_open : IsOpen a.domain := a.opened.prod isOpen_univ
theorem dom_zero : (0 : T × T) ∈ a.domain := ⟨a.zero,trivial⟩
theorem regular : ContDiffOn ℝ ∞ a.force a.domain := fun z hz =>
  (a.smooth _ hz.1 z.2).contDiffWithinAt
theorem base : a.force 0=0 := by
  have k := a.quadratic 0 0 0
  simpa using! k

theorem linearization : fderiv ℝ a.force 0 = 0 := by
  apply ContinuousLinearMap.ext
  intro w
  have d : HasDerivAt (fun t : ℝ => t • w) w 0 := by simpa using! (hasDerivAt_id' (0:ℝ)).smul_const w
  have h := ((a.smooth _ a.zero 0).differentiableAt (by simp)).hasFDerivAt
    |>.comp_hasDerivAt_of_eq 0 d (by simp)
  have k : HasDerivAt (fun t : ℝ => (t • w.1,w.2)) (w.1,0) 0 := by
    simpa using! (((hasDerivAt_id' (0:ℝ)).smul_const w.1).prodMk (hasDerivAt_const 0 w.2))
  have b := ((a.smooth _ a.zero w.2).differentiableAt (by simp)).hasFDerivAt
    |>.comp_hasDerivAt_of_eq 0 k (by simp)
  have m := ((hasDerivAt_id' (0:ℝ)).pow 2).smul b
  have j : (a.force ∘ fun t : ℝ => t • w) =ᶠ[𝓝 0]
      (fun t : ℝ => t^2 • a.force (t • w.1,w.2)) :=
    Eventually.of_forall (fun t => a.quadratic (t • w.1) w.2 t)
  simpa using! h.unique (m.congr_of_eventuallyEq j)

theorem ok_zero : a.ok 0 := by
  intro t
  simpa using! a.dom_zero
theorem near : ∀ᶠ x in 𝓝 (0:Stage), a.ok x :=
  state.continuous.continuousAt.eventually ((paths_open a.dom_open).eventually_mem a.ok_zero)

theorem value {x : Stage} (h : a.ok x) (t : Clock) :
    a.reaction x t = a.force (position x t,speed x t) := post_eq a.regular.continuousOn h t

theorem reaction_zero : a.reaction 0=0 := by
  apply ContinuousMap.ext
  intro t
  rw [a.value a.ok_zero]
  simpa using! a.base

theorem smooth_reaction : ContDiffAt ℝ ∞ a.reaction 0 :=
  (post_smoothAt a.dom_open a.regular a.ok_zero).comp 0 state.contDiff.contDiffAt

theorem smooth_equation : ContDiffAt ℝ ∞ a.equation 0 :=
  contDiffAt_id.sub (contDiffAt_const.prodMk a.smooth_reaction)

theorem zero_eq : a.equation 0=0 := by simp [equation,a.reaction_zero]

theorem reaction_D : HasFDerivAt a.reaction (0 : Stage →L[ℝ] Path T) 0 := by
  have h := (post_D a.dom_open a.regular a.ok_zero).comp 0 state.hasFDerivAt
  have d := ((contDiffOn_infty_iff_fderiv_of_isOpen a.dom_open).mp a.regular).2.continuousOn
  have k : post (fderiv ℝ a.force) (state 0) = 0 := by
    apply ContinuousMap.ext
    intro t
    rw [post_eq d a.ok_zero]
    simp [a.linearization]
  rw [k,map_zero,ContinuousLinearMap.zero_comp] at h
  exact h

theorem equation_D : HasFDerivAt a.equation (ContinuousLinearMap.id ℝ Stage) 0 := by
  have k := (hasFDerivAt_id (0:Stage) (𝕜:=ℝ)).sub
    ((hasFDerivAt_const (0:T) (0:Stage)).prodMk a.reaction_D)
  have m : ContinuousLinearMap.prod (0 : Stage →L[ℝ] T) (0 : Stage →L[ℝ] Path T)=0 := rfl
  rw [m,sub_zero] at k
  exact k

theorem equation_iff (x : Stage) (v : T) :
    a.equation x=(v,0) ↔ x.1=v ∧ x.2=a.reaction x := by
  simp only [equation,Prod.ext_iff,Prod.fst_sub,sub_zero,Prod.snd_sub,sub_eq_zero]

#print axioms linearization
#print axioms smooth_equation
#print axioms equation_D
end Spray
end PC3461.Geodesic
end
