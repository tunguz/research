import RimSpin

/- The equivariant homeomorphism lifts smoothly over a whole normal
disk, including its center. No smooth choice of polar angle is needed. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
namespace PC3461.Bridge.Built
open LensTorus Global PC3461.Action PC3461.Field Walk Orbit Rim
variable {H : Type*} [TopologicalSpace H] [AddAction Torus H] {a : Data H}
    {d : Line.Model H} {k : Track a d} {Λ : ℝ} (o : Built k Λ)

def roll (k : Track a d) (l rev : Bool) (z : ℂ) :=
  rotateS (twirl l rev z) (initial (index k (k.raw.ray (side l) ‖z‖)))

include o in
theorem roll_smooth {l : Bool} (j : k.raw.Axis (side l)) (rev : Bool) :
    ContDiffAt ℝ ∞ (fun z => (roll k l rev z).val) 0 := by
  have eq : (fun z => (roll k l rev z).val) =ᶠ[𝓝 (0:ℂ)]
      fun z => arrange l (orient rev z*↑(shrink j z)) (remain j z : ℂ) := by
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) j.pos] with z hz
    rw [Metric.mem_ball,dist_zero_right] at hz
    have u := o.at_time (Rim.along (b:=j) (t:=‖z‖) ⟨norm_nonneg _,hz⟩)
    change rotate _ (initial _).val = _
    rw [initial_val u.1,index,shape j o.g.i.geometry z hz,rotate_formula]
  have f := (orient_smooth rev).contDiffAt.mul
    (Complex.ofRealCLM.contDiff.contDiffAt.comp 0 (smooth_shrink j o.g.i.geometry))
  have g := Complex.ofRealCLM.contDiff.contDiffAt.comp 0 (smooth_remain j)
  apply ContDiffAt.congr_of_eventuallyEq _ eq
  cases l
  · exact g.prodMk f
  exact f.prodMk g

theorem disk_lift {p : H} {b : Action.Frame} {P Q : Rod} {w : Torus}
    (u : Axis (a.action.chart p) b P Q) {l : Bool} (j : k.raw.Axis (side l))
    (sg : rodAt l o.P o.Q=P ∨ rodAt l o.P o.Q= -P)
    (path : ∀ᶠ x in 𝓝[≥] (0:ℝ), k.path (k.raw.ray (side l) x) = w +ᵥ a.coord p (x • b.f)) :
    ∃ F : ℂ → S3, ContDiffAt ℝ ∞ (fun z => (F z).val) 0 ∧
      ∀ᶠ z in 𝓝 0, orbit o.u (F z)=o.φ (w+ᵥa.coord p (disk b z)) := by
  obtain ⟨rev,e⟩ := turns_flip sg
  refine ⟨roll k l rev,o.roll_smooth j rev,?_⟩
  have h : Tendsto (fun z : ℂ => ‖z‖) (𝓝 (0:ℂ)) (𝓝[≥] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using continuous_norm.continuousAt (x:=(0:ℂ)) |>.tendsto,
      Eventually.of_forall (fun _ => norm_nonneg _)⟩
  have src := (a.coord p).open_source.eventually_mem (a.action.chart p).at_zero
  have c : Tendsto (fun z : ℂ => ‖z‖ • b.f) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun z : ℂ => ‖z‖ • b.f) by fun_prop).continuousAt (x:=(0:ℂ)) |>.tendsto
  filter_upwards [h.eventually path, c.eventually src,Metric.ball_mem_nhds (0:ℂ) j.pos]
    with z hz hs hr
  rw [Metric.mem_ball,dist_zero_right] at hr
  have v := Rim.along (b:=j) (t:=‖z‖) ⟨norm_nonneg _,hr⟩
  have eq : b.combine (0,(‖z‖:ℂ))=‖z‖ • b.f := by simp [b.normal]
  have r := u.acts (Rim.bearing z) (z:=(‖z‖:ℂ)) (by rw [eq]; exact hs)
  rw [eq,Rim.bearing_spec] at r
  rw [roll,←o.carried v,e,hz,←add_vadd,add_comm,add_vadd]
  exact congrArg o.φ (congrArg (fun q : H => w +ᵥ q) r)

#print axioms roll_smooth
#print axioms disk_lift
end PC3461.Bridge.Built
end
