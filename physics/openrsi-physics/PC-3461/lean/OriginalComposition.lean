import OriginalPatch

/- Compose full metric comparisons, and invert a local representative by the smooth inverse function theorem. -/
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

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {𝒜 : Set (Patch X)} {ℬ : Set (Patch Y)} {𝒞 : Set (Patch Z)}
    {P : Patch X} {Q : Patch Y} {R : Patch Z} {x y : E} {f g : E → E}
    {φ : X ≃ₜ Y} {ψ : Y ≃ₜ Z} {c t : ℝ}

theorem Carries.trans (h : Carries 𝒜 ℬ φ c) (j : Carries ℬ 𝒞 ψ t) (b : Covers ℬ) :
    Carries 𝒜 𝒞 (φ.trans ψ) (t*c) := by
  intro P hp R hr x hx f cf hf e
  obtain ⟨Q,hq,z,hz,u⟩ := b (φ (P.proj x))
  obtain ⟨g,cg,eg,l⟩ := lift hx hz u
  have hg : g x ∈ Q.dom := eg.symm ▸ hz
  have target : R.proj (f x) = ψ (Q.proj (g x)) := by
    rw [l.self_of_nhds]
    exact e.self_of_nhds
  obtain ⟨k,ck,ek,r⟩ := lift hg hf target
  have hk : k (g x) ∈ R.dom := ek.symm ▸ hf
  have eq := same e (l.trans r cg) hf ek cf (ck.comp cg)
  obtain ⟨sg,mg⟩ := h _ hp _ hq _ hx g cg hg l
  obtain ⟨sk,mk⟩ := j _ hq _ hr _ hg k ck hk r
  refine ⟨(sk.comp x sg).congr_of_eventuallyEq eq,fun w => ?_⟩
  unfold AdSGeometry.D
  rw [eq.self_of_nhds,eq.fderiv_eq,fderiv_comp x (sk.differentiableAt (by simp))
    (sg.differentiableAt (by simp)),ContinuousLinearMap.comp_apply,Function.comp_apply,mk,mg,mul_assoc]

theorem inverse_smooth (s : ContDiffAt ℝ ∞ f (g x))
    (b : Function.Bijective (Jac f (g x))) (cg : ContinuousAt g x)
    (e : f ∘ g =ᶠ[𝓝 x] id) :
    ContDiffAt ℝ ∞ g x ∧ ∀ u, Jac f (g x) (Jac g x u) = u := by
  let A := ContinuousLinearEquiv.ofBijective (Jac f (g x)) (LinearMap.ker_eq_bot.mpr b.1)
    (LinearMap.range_eq_top.mpr b.2)
  have d : HasFDerivAt f A.toContinuousLinearMap (g x) := (s.differentiableAt (by simp)).hasFDerivAt
  have l := (s.hasStrictFDerivAt' d (by simp)).eventually_left_inverse
  have a := s.to_localInverse d (by simp)
  have h : f (g x) = x := e.self_of_nhds
  have t : ContDiffAt ℝ ∞ g x := by
    have z : ContDiffAt ℝ ∞ (s.localInverse d (by simp)) x :=
      Eq.mp (congrArg (ContDiffAt ℝ ∞ (s.localInverse d (by simp))) h) a
    apply z.congr_of_eventuallyEq
    filter_upwards [cg.eventually l,e] with y hy ey
    change f (g y) = y at ey
    exact hy.symm.trans (congrArg (s.localInverse d (by simp)) ey)
  refine ⟨t,fun u => ?_⟩
  exact DFunLike.congr_fun (((s.differentiableAt (by simp)).hasFDerivAt.comp x
    (t.differentiableAt (by simp)).hasFDerivAt).unique
    ((hasFDerivAt_id (𝕜:=ℝ) x).congr_of_eventuallyEq e)) u

#print axioms Carries.trans
#print axioms inverse_smooth
end PC3461.Original
end
