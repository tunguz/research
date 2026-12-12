import RimTurns
import RimTube

/- Local lifts in centered charts propagate around a whole orbit. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace PC3461.Bridge.Built
open LensTorus Global PC3461.Action PC3461.Field Walk Orbit Rim
variable {H : Type*} [TopologicalSpace H] [AddAction Torus H] {a : Data H}
    {d : Line.Model H} {k : Track a d} {Λ : ℝ} (o : Built k Λ)

def Lift (o : Built k Λ) (p : H) (w : Torus) : Prop :=
  ∃ f : T → S3, ContDiffAt ℝ ∞ (fun x => (f x).val) 0 ∧
    ∀ᶠ x in 𝓝 0, Global.orbit o.u (f x) = o.φ (w +ᵥ a.coord p x)

theorem by_action {p : H} {w : Torus} {f : T → S3} {v : T → Action.Plane}
    (c : ContDiffAt ℝ ∞ (fun x => (f x).val) 0) (g : ContDiffAt ℝ ∞ v 0)
    (r : ∀ᶠ x in 𝓝 0, ∃ y : H, o.φ y = Global.orbit o.u (f x) ∧
      LensLattice.reduce (v x) +ᵥ y = w +ᵥ a.coord p x) : o.Lift p w := by
  refine ⟨fun x => rotateS (LensLattice.reduce (adjust o.P o.Q (v x))) (f x),
    rotate_smooth c ((smooth_adjust _ _).contDiffAt.comp 0 g),?_⟩
  filter_upwards [r] with x hx
  obtain ⟨y,hy,e⟩ := hx
  rw [←o.glued.2 _ y _ hy,adjust_eq o.s.independent,e]

variable [ContinuousVAdd Torus H]
theorem axis_lift {p : H} {b : Action.Frame} {P Q : Rod} {w : Torus}
    (u : Axis (a.action.chart p) b P Q) {l : Bool} (j : k.raw.Axis (side l))
    (sg : rodAt l o.P o.Q=P ∨ rodAt l o.P o.Q= -P)
    (path : ∀ᶠ x in 𝓝[≥] (0:ℝ), k.path (k.raw.ray (side l) x) = w +ᵥ a.coord p (x • b.f)) :
    o.Lift p w := by
  obtain ⟨f,c,i⟩ := o.disk_lift u j sg path
  obtain ⟨g,e,m,t⟩ := tube u
  have g₀ : (g 0).2=0 := by simp [e]
  have h : Tendsto (fun x => (g x).2) (𝓝 0) (𝓝 0) := by
    simpa only [g₀] using m.snd.continuousAt.tendsto
  refine o.by_action (f:=fun x => f (g x).2) (v:=fun x => (g x).1 • direction Q)
    ((show ContDiffAt ℝ ∞ (fun z => (f z).val) (g 0).2 by rw [g₀]; exact c).comp
      (f:=fun x => (g x).2) 0 m.snd) (m.fst.smul contDiffAt_const) ?_
  filter_upwards [t,h.eventually i] with x hx ix
  refine ⟨_,ix.symm,?_⟩
  rw [hx,←add_vadd,←add_vadd,add_comm]
  rfl

theorem transport {p q : H} {w t : Torus} (h : o.Lift p w) (e : t +ᵥ p=q) : o.Lift q 0 := by
  have r : Rel a q p 0 0 (-t) :=
    ⟨(a.action.chart q).at_zero,(a.action.chart p).at_zero,by
      simp only [Data.coord,(a.action.chart q).center,(a.action.chart p).center,←e,neg_vadd_vadd]⟩
  obtain ⟨f,c,m⟩ := h
  obtain ⟨v,hv⟩ := LensLattice.surjective (t-w)
  let g := shift a q p (-t)
  have g₀ : g 0=0 := r.at_point
  have j : Tendsto g (𝓝 0) (𝓝 0) := by
    simpa only [r.at_point] using r.smooth.continuousAt.tendsto
  have z : ContinuousAt (fun y => (-t) +ᵥ a.coord q y) 0 :=
    (continuous_const_vadd (-t)).continuousAt.comp ((a.coord q).continuousAt r.source)
  refine o.by_action (f:=fun x => f (g x)) (v:=fun _ => v)
    ((show ContDiffAt ℝ ∞ (fun y => (f y).val) (g 0) by rw [g₀]; exact c).comp
      (f:=g) 0 r.smooth) contDiffAt_const ?_
  filter_upwards [j.eventually m,z.eventually ((a.coord p).open_target.eventually_mem r.hit)]
    with x hx ix
  refine ⟨_,hx.symm,?_⟩
  have gy : a.coord p (g x) = (-t) +ᵥ a.coord q x := (a.coord p).right_inv ix
  rw [gy,hv,←add_vadd,sub_add_cancel,vadd_neg_vadd,zero_vadd]

#print axioms axis_lift
#print axioms transport
end PC3461.Bridge.Built
end
