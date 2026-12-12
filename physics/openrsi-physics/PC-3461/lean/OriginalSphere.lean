import OriginalRegular

/- The angular lift and the radial change in arbitrary coordinates, including points on the two collapsed circles. -/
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

variable {p : H} {x : E} (o : Built k Λ)

def Spherical : Prop := ∀ p : H, ∃ f : Action.T → S3,
  ContDiffAt ℝ ∞ (fun y => (f y).val) 0 ∧
    ∀ᶠ y in 𝓝 0, orbit o.u (f y) = o.φ (a.coord p y)

theorem centered (B : MetricAtlas.Rechart A a) (hx : x ∈ domain A p) :
    ∃ (q : H) (f : E → Action.T), f x=0 ∧ ContDiffAt ℝ ∞ f x ∧
       ∀ᶠ y in 𝓝 x, a.coord q (f y) = A.coord p (rest y) := by
  let q := A.coord p (rest x)
  let b := Field.transition (A.coord p) (A.coord q) 0 ∘ rest
  let f := (B.φ q).symm ∘ b
  have l : A.coord p (rest x) ∈ (A.coord q).target :=
    show q ∈ (A.coord q).target by
      simpa [A.point] using (A.coord q).map_source (A.at_zero q)
  have c : ContDiffAt ℝ ∞ b x := (Original.change hx l).1.comp x rest.contDiff.contDiffAt
  have eq : b x = 0 := by
    simpa [b,Field.transition,show A.coord p (rest x)=q from rfl,A.point] using
      (A.coord q).left_inv (A.at_zero q)
  have h : b x ∈ (B.φ q).target := by
    rw [eq]
    simpa [B.centered] using (B.φ q).map_source (B.here q)
  have i : ContDiffAt ℝ ∞ f x :=
    ((B.reverse q).contDiffAt ((B.φ q).open_target.mem_nhds h)).comp x c
  have e : f x=0 := by
    simpa [f,eq,B.centered] using (B.φ q).left_inv (B.here q)
  refine ⟨q,f,e,i,?_⟩
  have g := ((A.coord p).continuousAt hx).comp rest.continuous.continuousAt
  have m : f x ∈ (a.coord q).source := e.symm ▸ (a.action.chart q).at_zero
  filter_upwards [g.eventually ((A.coord q).open_target.eventually_mem l),
    c.continuousAt.eventually ((B.φ q).open_target.eventually_mem h),
    i.continuousAt.eventually ((a.coord q).open_source.eventually_mem m)] with y hy by' fy
  rw [B.chart q fy,Function.comp_apply,show B.φ q (f y) = b y from (B.φ q).right_inv by']
  simpa [b,Field.transition] using (A.coord q).right_inv hy

theorem lift_sphere (B : MetricAtlas.Rechart A a) (h : Spherical o) (hx : x ∈ domain A p) :
    ∃ Z : E → S3, ContDiffAt ℝ ∞ (fun y => (Z y).val) x ∧
      ∀ᶠ y in 𝓝 x, orbit o.u (Z y) = o.φ (A.coord p (rest y)) := by
  obtain ⟨q,f,e,c,j⟩ := centered B hx
  obtain ⟨b,r,s⟩ := h q
  rw [← e] at r s
  refine ⟨b ∘ f,r.comp x c,?_⟩
  filter_upwards [j,c.continuousAt.eventually s] with y hy ey
  rw [Function.comp_apply,ey,hy]

theorem smooth_radius {Z : E → S3} (h : ContDiffAt ℝ ∞ (fun y => (Z y).val) x) :
    ContDiffAt ℝ ∞ (fun y => o.radius (orbit o.u (Z y))) x := by
  have c : ContDiffAt ℝ ∞ (fun y => coord (Z y)) x :=
    (h.fst.norm_sq ℝ).sub (h.snd.norm_sq ℝ)
  have j : ContDiffAt ℝ ∞ (fun y => o.p.space.G (coord (Z y))) x := by
    apply contDiffWithinAt_univ.mp
    exact (o.p.space.model.cg _ (coord_mem (Z x))).comp x c.contDiffWithinAt
      (fun y _ => coord_mem (Z y))
  exact contDiffAt_const.div j (o.p.space.model.pg _ (coord_mem (Z x))).ne'

#print axioms centered
#print axioms lift_sphere
#print axioms smooth_radius
end PC3461.Original
end
