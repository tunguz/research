import BridgePull

/- Use any choice of angular origin about a given regular point. -/
open Set Matrix Filter Topology BiaxialHorizon
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace PC3461.Bridge
open PC3461.Field LensTorus Polar Walk Orbit Global AdSGeometry
local notation "Jac" => AdSGeometry.D
variable {H : Type*} [TopologicalSpace H] [AddAction Torus H]
    {a : Data H} {d : Line.Model H} {k : Track a d}
    {A : MetricAtlas H} {Λ : ℝ} {F : H → ℝ}

def position (k : Track a d) (w : Torus) (x : E) : ℝ × ℝ × H :=
  (v x,r x,Intrinsic.orbitPoint k w (turnsRad x,ξ x))

theorem translate (k : Track a d) (y : ℝ × ℝ) (x : E) :
    direct k (Global.shift x ![y.1,y.2]) = position k (LensLattice.reduce y) x := by
  have e : turnsRad (Global.shift x ![y.1,y.2]) = y + turnsRad x := by
    ext <;> simp [turnsRad,shift_theta,shift_eta] <;> field_simp <;> ring
  simp [direct,position,Intrinsic.orbitPoint,e]

theorem shifted (Λ : ℝ) (k : Raw) (x u : E) (z : Plane) :
    Distance.gaussian Λ k (Global.shift x z) u = Distance.gaussian Λ k x u := by
  simp [Distance.gaussian]

namespace Built
variable (o : Built k Λ) {x : E}

theorem representative (w : Torus) (hx : ξ x ∈ Ioo 0 k.L) :
    ∃ f : E → E, f x ∈ band ∧ ContDiffAt ℝ ∞ f x ∧
      (∀ᶠ y in 𝓝 x, projection o.p.space o.u (f y) = o.homeo (position k w y)) ∧
      ∀ u, o.p.space.chart.g (f x) (Jac f x u) (Jac f x u) =
        -Λ*Distance.gaussian Λ k.raw x u := by
  obtain ⟨y,rfl⟩ := LensLattice.surjective w
  let F := fun z => Global.shift z ![y.1,y.2]
  have h : ξ (F x) ∈ Ioo 0 k.L := by rwa [show ξ (F x) = ξ x from shift_x _ _]
  obtain ⟨m,i⟩ := o.open_chart h
  have f : ContDiffAt ℝ ∞ F x := by unfold F Global.shift; fun_prop
  refine ⟨o.normalize ∘ F,m,i.comp x f,?_,fun u => ?_⟩
  · filter_upwards [ξ.continuous.continuousAt.eventually (isOpen_Ioo.eventually_mem hx)] with z hz
    rw [← translate,Function.comp_apply]
    exact (o.normalized (x:=F z) (by unfold F; rw [shift_x]; exact Ioo_subset_Icc_self hz)).symm
  have j : HasFDerivAt F (ContinuousLinearMap.id ℝ E) x := (hasFDerivAt_id _).add_const _
  have e : Jac (o.normalize ∘ F) x u = Jac o.normalize (F x) u :=
    DFunLike.congr_fun (((i.differentiableAt (by simp)).hasFDerivAt.comp x j).fderiv) u
  rw [e,Function.comp_apply,o.pull h,show Distance.gaussian Λ k.raw (F x) u =
    Distance.gaussian Λ k.raw x u from shifted _ _ _ _ _]
end Built

#print axioms translate
#print axioms shifted
#print axioms Built.representative
end PC3461.Bridge
end
