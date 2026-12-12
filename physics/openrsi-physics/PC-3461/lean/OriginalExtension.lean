import OriginalSphere

/- Transfer the full metric in every continuous local representative, through both singular orbits. -/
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

variable {p : H} {x : E} {g : E → E} {s ψ : ℝ} {o : Built k Λ}

def Represents (o : Built k Λ) (A : MetricAtlas H) (p : H) (s ψ : ℝ) (g : E → E) (x : E) :=
  ∀ᶠ y in 𝓝 x, Atlas.project o.u s ψ (g y) = o.homeo (project A p y)

theorem Represents.smooth (B : MetricAtlas.Rechart A a) (S : Spherical o) (hx : x ∈ domain A p)
    (hg : g x ∈ Atlas.dom) (c : ContinuousAt g x) (h : Represents o A p s ψ g x) :
    ContDiffAt ℝ ∞ g x := by
  obtain ⟨Z,sm,e⟩ := lift_sphere o B S hx
  have j : ContDiffAt ℝ ∞ (fun y => Atlas.sector (g y)) x := by
    apply Atlas.through (w:=o.u) (t:=s) (χ:=ψ) (H:=Z) hg c sm (Eventually.of_forall fun _ => rfl)
    filter_upwards [h,e] with y hy ey
    exact ey.trans (congrArg (fun z => z.2.2) hy.symm)
  have t : ContDiffAt ℝ ∞ (fun y => v (g y)) x :=
    v.contDiff.contDiffAt.congr_of_eventuallyEq (h.mono (fun _ hy => congrArg (fun z : Spacetime o.u => z.1) hy))
  have l : ContDiffAt ℝ ∞ (fun y => r (g y)) x := by
    apply (r.contDiff.contDiffAt.mul (smooth_radius o sm)).congr_of_eventuallyEq
    filter_upwards [h,e] with y hy ey
    change r (g y) = r y * o.radius (orbit o.u (Z y))
    rw [ey]
    exact congrArg (fun z => z.2.1) hy
  have cs : ContDiff ℝ ∞ Atlas.split := by unfold Atlas.split; fun_prop
  exact cs.contDiffAt.comp x (t.prodMk (l.prodMk j))

theorem Represents.pull [ContinuousVAdd Torus H] [T2Space H]
    (B : MetricAtlas.Rechart A a) (S : Spherical o) (vac : Intrinsic.Vacuum A Λ F)
    (C : Continuous F) (D : Atlas.Filling o.p.space s) (hs : s^2=1)
    (hx : x ∈ domain A p) (hg : g x ∈ Atlas.dom) (c : ContinuousAt g x)
    (h : Represents o A p s ψ g x) (u : E) :
    D.field (g x) (Jac g x u) = -Λ*field A F p x u := by
  have sm := h.smooth B S hx hg c
  have der : ContinuousAt (fun y => Jac g y u) x :=
    (sm.continuousAt_fderiv (by simp)).clm_apply continuousAt_const
  have l : ContinuousAt (fun y => D.field (g y) (Jac g y u)) x :=
    (D.smooth o.p.twisted hs hg (Jac g x u)).continuousAt.comp
      (f:=fun y => (g y, Jac g y u)) (c.prodMk_nhds der)
  have r : ContinuousAt (fun y => -Λ*field A F p y u) x :=
    continuousAt_const.mul (field_cont C hx u)
  apply tendsto_nhds_unique_of_frequently_eq l.tendsto r.tendsto
  have ev := (sm.of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)
  apply ((frequent o hx).and_eventually (((opened A p).eventually_mem hx).and
    ((c.eventually (Atlas.opened.eventually_mem hg)).and (ev.and h.eventually_nhds)))).mono
  rintro y ⟨hy,my,gy,dy,ey⟩
  exact regular o B vac D hs my gy (dy.differentiableAt (by simp)) hy ey u

#print axioms Represents.smooth
#print axioms Represents.pull
end PC3461.Original
end
