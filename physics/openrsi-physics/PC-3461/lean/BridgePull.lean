import BridgeAngular

/- The normalized five-dimensional metric pulled back to proper-distance Gaussian null coordinates, with the original cosmological scale. -/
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
namespace Built
variable (o : Built k Λ)

variable {x : E}

theorem open_chart (hx : ξ x ∈ Ioo 0 k.L) :
    o.normalize x ∈ band ∧ ContDiffAt ℝ ∞ o.normalize x := by
  obtain ⟨i,_,b⟩ := Distance.chart_inverse o.g.i.geometry o.g.orientation hx
  exact ⟨(o.p.maps _).mpr i,o.p.smooth_pair.1.contDiffAt.comp x b⟩

theorem pull (hx : ξ x ∈ Ioo 0 k.L) (u : E) :
    o.p.space.chart.g (o.normalize x) (Jac o.normalize x u) (Jac o.normalize x u) =
      -Λ*Distance.gaussian Λ k.raw x u := by
  let f := Distance.outputMap k.raw o.g.i.data o.g.M
  let h := Distance.inputMap k.raw o.g.i.data o.g.M
  obtain ⟨i,b,c⟩ := Distance.chart_inverse o.g.i.geometry o.g.orientation hx
  change h (f x)=x at b
  have cf : DifferentiableAt ℝ f x := c.differentiableAt (by simp)
  have ch : DifferentiableAt ℝ h (f x) :=
    (Distance.chart_forward o.g.i.geometry o.g.orientation i).2.2.differentiableAt (by simp)
  have e : h ∘ f =ᶠ[𝓝 x] id := by
    filter_upwards [ξ.continuous.continuousAt.eventually (isOpen_Ioo.eventually_mem hx)] with y hy
    exact (Distance.chart_inverse o.g.i.geometry o.g.orientation hy).2.1
  have r : Jac h (f x) (Jac f x u) = u :=
    DFunLike.congr_fun ((ch.hasFDerivAt.comp x cf.hasFDerivAt).unique
      ((hasFDerivAt_id _).congr_of_eventuallyEq e)) u
  have w := Distance.input_pull o.g.i.geometry o.g.orientation o.p i (o.g.constant _ i)
    (o.g.angular _ (Ioo_subset_Icc_self i)) (Jac f x u)
  change Distance.gaussian Λ k.raw (h (f x)) (Jac h (f x) (Jac f x u)) = _ at w
  rw [b,r] at w
  have g : Jac o.normalize x u = Jac o.p.change (f x) (Jac f x u) :=
    DFunLike.congr_fun (((o.p.smooth_pair.1.differentiable (by simp) _).hasFDerivAt.comp x
      cf.hasFDerivAt).fderiv) u
  rw [g,w]
  exact o.p.pullback i _ _

end Built

#print axioms Built.open_chart
#print axioms Built.pull
end PC3461.Bridge
end
