import OriginalPull

/- Transfer the normalized metric to arbitrary original coordinates at all free orbits. The points where this applies are dense in each original chart. -/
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

variable {p : H} {x : E} {w : Torus} {s ψ : ℝ} {g : E → E}
    (o : Built k Λ)

theorem free {p : H} {v r : ℝ}
    (h : o.homeo (v,r,p) ∈ projection o.p.space o.u '' band) :
    ∃ t ∈ Ioo 0 k.L, ∃ w : Torus, w +ᵥ k.path t = p := by
  obtain ⟨z,w,e⟩ := o.s.meets p
  rw [o.path] at e
  refine ⟨time k z,?_,w,e⟩
  have j := ((ambient o.p.twisted o.u).axes _).mp h
  change radialCoord o.u (o.φ p)^2 ≠ 1 at j
  obtain ⟨i,l⟩ := on_time o.g.i.geometry o.p z
  rw [← e,o.scalar i,l] at j
  apply o.g.i.geometry.inside
  apply (o.p.opened _).mpr
  refine ⟨z.property.1.lt_of_ne (fun eq => j ?_),z.property.2.lt_of_ne (fun eq => j ?_)⟩
  · rw [← eq]; norm_num
  rw [eq]; norm_num

theorem frequent (hx : x ∈ domain A p) :
    ∃ᶠ y in 𝓝 x, o.homeo (project A p y) ∈ projection o.p.space o.u '' band := by
  have d := (ambient o.p.twisted o.u).dense.preimage o.homeo.isOpenMap
  obtain ⟨e,he,eq⟩ := chart A p x hx
  rw [eq]
  have c := mem_closure_iff_frequently.mp (d (e x))
  rw [← e.map_nhds_eq he,frequently_map] at c
  exact c

theorem regular [ContinuousVAdd Torus H] [T2Space H] (B : MetricAtlas.Rechart A a)
    (vac : Intrinsic.Vacuum A Λ F) (D : Atlas.Filling o.p.space s) (hs : s^2=1)
    (hx : x ∈ domain A p) (hg : g x ∈ Atlas.dom) (dg : DifferentiableAt ℝ g x)
    (j : o.homeo (project A p x) ∈ projection o.p.space o.u '' band)
    (e : ∀ᶠ y in 𝓝 x, Atlas.project o.u s ψ (g y) = o.homeo (project A p y)) (u : E) :
    D.field (g x) (Jac g x u) = -Λ*field A F p x u := by
  obtain ⟨t,ht,w,rw⟩ := free o j
  have h : w +ᵥ k.path t ∈ (A.coord p).target := rw.symm ▸ (A.coord p).map_source hx
  obtain ⟨f,b⟩ := spatial B ht h
  let z : E := (v x,r x,t,0,0)
  have az : args z=(0,t) := by
    change ((0/(2*Real.pi),0/(2*Real.pi)),t)=_
    simp
  have c : Spatial A k w (args z) p f := az.symm ▸ b
  have d : f (args z) = rest x := by
    apply (A.coord p).injOn c.inside hx
    rw [c.point.self_of_nhds,az,Intrinsic.orbitPoint]
    simpa using rw
  have atz : sweep f z=x := Original.ext rfl rfl d
  obtain ⟨v,rfl⟩ := c.onto u
  have dr : DifferentiableAt ℝ g (sweep f z) := atz.symm ▸ dg
  have m : g (sweep f z) ∈ Atlas.dom := atz.symm ▸ hg
  have eq : ∀ᶠ y in 𝓝 z, Atlas.project o.u s ψ (g (sweep f y)) = o.homeo (position k w y) := by
    have near : Tendsto (sweep f) (𝓝 z) (𝓝 x) := by
      simpa only [atz] using c.diff.continuousAt.tendsto
    filter_upwards [near.eventually e,c.represents] with y ey ry
    rw [ey,ry]
  have a := o.disk_pull D hs (x:=z) ht m (dr.comp z c.diff) eq v
  unfold AdSGeometry.D at *
  rw [Function.comp_apply,fderiv_comp z dr c.diff,ContinuousLinearMap.comp_apply,
    ← c.gaussian (Intrinsic.reduce B vac k).2 ht,atz] at a
  exact a

#print axioms free
#print axioms frequent
#print axioms regular
end PC3461.Original
end
