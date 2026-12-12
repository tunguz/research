import OriginalMetric

/- A map preserving metric squares up to a nonzero factor has invertible differential. Original coordinate changes have nonsingular spatial derivative. -/
open Set Matrix Filter Topology BiaxialHorizon
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace PC3461.Original
open PC3461.Bridge PC3461.Field LensTorus Polar Walk Orbit Global AdSGeometry
local notation "Jac" => AdSGeometry.D
variable {H : Type*} [TopologicalSpace H] [AddAction Torus H]
    {a : Data H} {d : Line.Model H} {k : Track a d}
    {A : MetricAtlas H} {Λ : ℝ} {F : H → ℝ}

variable {p q : H} {x : E} {u : Action.T}

theorem rank (hx : x ∈ domain A p) (F : H → ℝ) {f : E →L[ℝ] E}
    {c : ℝ} (hc : c ≠ 0) {b : E → ℝ} (h : ∀ w, b (f w) = c*field A F p x w) :
    Function.Bijective f := by
  have inj : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    intro w hw
    have i (z : E) : field A F p x (w+z) = field A F p x z := by
      apply mul_left_cancel₀ hc
      rw [← h,← h,map_add,hw,zero_add]
    have t : field A F p x w = 0 := by simpa [field] using i 0
    have l := i M
    simp [field,show rest M=0 from rfl] at l
    unfold field at t
    have b : v w = 0 := by linarith
    have m : rest w=0 := by
      by_contra ne
      have := A.positive p _ hx _ ne
      simp [b] at t
      exact this.ne' t
    have j := i AdSGeometry.T
    have d : r w=0 := by
      simp [field,b,m,show rest AdSGeometry.T=0 from rfl,show r AdSGeometry.T=0 from rfl,
        show v AdSGeometry.T=1 from rfl] at j
      linarith
    apply Original.ext <;> simp [b,d,m]
  exact ⟨inj,LinearMap.surjective_of_injective (f:=f.toLinearMap) inj⟩

theorem change (j : u ∈ (A.coord p).source) (l : A.coord p u ∈ (A.coord q).target) :
    let f := transition (A.coord p) (A.coord q) 0
    ContDiffAt ℝ ∞ f u ∧ Function.Bijective (fderiv ℝ f u) ∧
    (∀ v w, A.g q (f u) (fderiv ℝ f u v) (fderiv ℝ f u w) = A.g p u v w) ∧
    ∀ v, A.h q (f u) (fderiv ℝ f u v) = A.h p u v := by
  intro f
  have iv := A.invariant p q 0 u j (by rwa [zero_vadd])
  have sm := A.smooth p q (0,u) j (by simpa)
  have h : ContDiffAt ℝ ∞ f u := by
    simpa [Function.comp_def,f] using sm.comp (f:=fun z => (0,z)) u
      (contDiffAt_const.prodMk contDiffAt_id)
  have inj : Function.Injective (fderiv ℝ f u) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro w hw
    by_contra ne
    have e := A.positive p _ j _ ne
    rw [← iv.1,show fderiv ℝ (transition (A.coord p) (A.coord q) 0) u w=0 from hw] at e
    simp at e
  exact ⟨h,⟨inj,LinearMap.surjective_of_injective (f:=(fderiv ℝ f u).toLinearMap) inj⟩,iv⟩

#print axioms rank
#print axioms change
end PC3461.Original
end
