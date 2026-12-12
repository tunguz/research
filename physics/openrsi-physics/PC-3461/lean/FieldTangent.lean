import FieldShift

/- Regularity and covariance of the infinitesimal torus generators. -/
open Set Filter Topology BiaxialHorizon
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1550000
noncomputable section
namespace PC3461.Field
open LensTorus PC3461.Action Polar
variable {H : Type*} [TopologicalSpace H] [AddAction Torus H]
variable {a : Data H} {p q : H} {u v n : T} {t : Torus}

theorem smooth_V (e : u ∈ (a.coord p).source) : ContDiffAt ℝ ∞ (V (a.coord p)) u := by
  have S : ContDiffAt ℝ ∞ (joint (a.coord p)) (0,u) :=
    a.smooth p p (0,u) e (self e).hit
  exact ContDiffAt.fderiv (f:=fun x w => joint (a.coord p) (w,x)) (g:=fun _ => 0)
    (S.comp (f:=fun z : T × Plane => (z.2,z.1)) (u,0) (by fun_prop)) contDiffAt_const (by simp)

theorem Data.smooth_G (e : u ∈ (a.coord p).source) (i j : Fin 2) :
    ContDiffAt ℝ ∞ (fun x => a.G p x i j) u :=
  ((a.smooth_g p u e).clm_apply ((smooth_V e).clm_apply contDiffAt_const)).clm_apply
    ((smooth_V e).clm_apply contDiffAt_const)

theorem Data.smooth_B (e : u ∈ (a.coord p).source) (i : Fin 2) :
    ContDiffAt ℝ ∞ (fun x => a.B p x i) u :=
  (a.smooth_h p u e).clm_apply ((smooth_V e).clm_apply contDiffAt_const)

variable [ContinuousVAdd Torus H]
namespace Rel
variable (e : Rel a p q u v t)
include e

theorem natural (w : Plane) :
    D a p q t u (V (a.coord p) u w) = V (a.coord q) v w := by
  have b : HasFDerivAt (shift a p q t) (D a p q t u) (joint (a.coord p) (0,u)) := by
    simp only [joint,move,map_zero,zero_vadd,(a.coord p).left_inv e.source]
    exact (e.smooth.differentiableAt (by simp)).hasFDerivAt
  have d := b.comp (f:=fun w : Plane => joint (a.coord p) (w,u)) 0 (tangential e.source)
  have E : (fun z : Plane => joint (a.coord q) (z,v)) =ᶠ[𝓝 0]
      shift a p q t ∘ (fun z : Plane => joint (a.coord p) (z,u)) := by
    have c := reduce_cont.vadd (continuous_const (y:=a.coord p u))
    have m : LensLattice.reduce 0 +ᵥ a.coord p u ∈ (a.coord p).target := by
      rw [map_zero,zero_vadd]; exact (a.coord p).map_source e.source
    filter_upwards [c.continuousAt.eventually ((a.coord p).open_target.eventually_mem m)] with z hz
    change LensLattice.reduce z +ᵥ a.coord p u ∈ (a.coord p).target at hz
    simp only [Function.comp_apply,joint,move,shift,transition,(a.coord p).right_inv hz,
      ← add_vadd]
    rw [add_comm,add_vadd,e.eq]
  exact DFunLike.congr_fun ((d.congr_of_eventuallyEq E).unique (tangential e.target)) w

theorem gram (i j : Fin 2) : a.G q v i j = a.G p u i j := by
  unfold Data.G generator
  rw [← e.natural,← e.natural,e.metric]

theorem form (i : Fin 2) : a.B q v i = a.B p u i := by
  unfold Data.B generator
  rw [← e.natural,e.covector]

end Rel

variable [T2Space H]

theorem rank {y : H} (k : Normal y) (h : Line.FreeAt y) :
    Function.Injective (velocity k.chart) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro w hw
  by_contra n
  obtain ⟨r,h₁⟩ := Action.nontrivial n
  exact h₁ (h _ (k.kernel.mp hw r))

theorem regular (e : u ∈ (a.coord p).source) (h : Line.FreeAt (a.coord p u)) :
    Function.Injective (V (a.coord p) u) := by
  intro x y k
  apply rank (a.action.chart _) h
  rw [← V_zero, ← (recenter e).natural,← (recenter e).natural,k]

#print axioms smooth_V
#print axioms Data.smooth_G
#print axioms Data.smooth_B
#print axioms Rel.natural
#print axioms Rel.gram
#print axioms Rel.form
#print axioms rank
#print axioms regular
end PC3461.Field
end
