import SourcePairPotential

/- Extending a horizon isometry by the identity on the two null
coordinates preserves every original spacetime chart. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
namespace PC3461.Original
open PC3461.Field LensTorus AdSGeometry
variable {H J : Type*} [TopologicalSpace H] [AddAction Torus H]
    [TopologicalSpace J] [AddAction Torus J]
    {A : MetricAtlas H} {A' : MetricAtlas J} {φ : H ≃ₜ J}
    {F : H → ℝ} {F' : J → ℝ} {Λ : ℝ}

def extend (f : Action.T → Action.T) (x : E) := flatten (v x,r x,f (rest x))

theorem extended {p : H} {q : J} {x : E} {f : Action.T → Action.T}
    (h : ∀ᶠ y in 𝓝 (rest x), A'.coord q (f y) = φ (A.coord p y)) :
    ∀ᶠ y in 𝓝 x, project A' q (extend f y)=product φ (project A p y) := by
  filter_upwards [rest.continuous.continuousAt.eventually h] with y hy
  exact congrArg (fun t => (v y,r y,t)) hy

theorem extend_cont {x : E} {f : Action.T → Action.T} (c : ContinuousAt f (rest x)) :
    ContinuousAt (extend f) x :=
  flatten.continuous.continuousAt.comp
    (v.continuous.continuousAt.prodMk (r.continuous.continuousAt.prodMk
      (c.comp rest.continuous.continuousAt)))

theorem extend_sm {x : E} {f : Action.T → Action.T} (c : ContDiffAt ℝ ∞ f (rest x)) :
    ContDiffAt ℝ ∞ (extend f) x :=
  flatten.contDiff.contDiffAt.comp x
    (v.contDiff.contDiffAt.prodMk (r.contDiff.contDiffAt.prodMk
      (c.comp x rest.contDiff.contDiffAt)))

theorem extend_deriv {x : E} {f : Action.T → Action.T} (c : ContDiffAt ℝ ∞ f (rest x)) (u : E) :
    fderiv ℝ (extend f) x u=flatten (v u,r u,fderiv ℝ f (rest x) (rest u)) :=
  DFunLike.congr_fun (flatten.hasFDerivAt.comp x (v.hasFDerivAt.prodMk (r.hasFDerivAt.prodMk
    (((c.differentiableAt (by simp)).hasFDerivAt).comp x rest.hasFDerivAt)))).fderiv u

theorem HorizonIso.product_isometry (h : HorizonIso A A' φ)
    (eq : Intrinsic.Vacuum A Λ F) (eq' : Intrinsic.Vacuum A' Λ F') :
    Preserves A F A' F' (product φ) := by
  intro p q x hx g cg hg e
  have ht : φ (A.coord p (rest x)) ∈ (A'.coord q).target := by
    have s : A'.coord q (rest (g x))=φ (A.coord p (rest x)) :=
      congrArg (fun z => z.2.2) e.self_of_nhds
    exact s ▸ (A'.coord q).map_source hg
  obtain ⟨f,cf,hf,m⟩ := spatial_chart (A:=A) (p:=p) (x:=rest x) hx ht
  obtain ⟨s,a,b⟩ := h p q _ hx f cf hf m
  have j : g =ᶠ[𝓝 x] extend f := by
    filter_upwards [e,extended (x:=x) m,cg.eventually ((opened A' q).eventually_mem hg),
      (extend_cont (x:=x) cf).eventually ((opened A' q).eventually_mem hf)]
      with y ey ry iy ky
    have l := ey.trans ry.symm
    exact Original.ext (congrArg (fun z : Body J => z.1) l) (congrArg (fun z : Body J => z.2.1) l)
      ((A'.coord q).injOn iy ky (congrArg (fun z : Body J => z.2.2) l))
  refine ⟨(extend_sm s).congr_of_eventuallyEq j,fun u => ?_⟩
  rw [j.self_of_nhds,AdSGeometry.D,j.fderiv_eq,extend_deriv s]
  change _ = 2*v u*r u + A'.g q (f (rest x)) (fderiv ℝ f (rest x) (rest u))
      (fderiv ℝ f (rest x) (rest u)) +
    2*r x*v u*A'.h q (f (rest x)) (fderiv ℝ f (rest x) (rest u)) +
      r x^2*v u^2*F' (A'.coord q (f (rest x)))
  rw [field,a,b,m.self_of_nhds,h.carries eq eq']

#print axioms HorizonIso.product_isometry
end PC3461.Original
end
