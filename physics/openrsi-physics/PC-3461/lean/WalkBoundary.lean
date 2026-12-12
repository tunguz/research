import WalkProfile

/- The proper-distance section satisfies the full two-axis Cartesian input data with independent primitive vectors. -/
open Set Filter Topology BiaxialHorizon
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1550000
noncomputable section
namespace PC3461.Walk
open LensTorus PC3461.Action Polar PC3461.Field Orbit
variable {H : Type*} [TopologicalSpace H] [AddAction Torus H]

variable {a : Data H} {d : Line.Model H} {f g : Segment → ℝ × H} {x y : Segment}
namespace Track
variable (k : Track a d) {p : H} {n : T} {b t z : ℝ} {w : Torus}
local notation "I" => Icc 0 k.L
local notation "J" => Ioo 0 k.L
variable {P Q : Rod} (c : Line.AxisAt (k.path 0) P) (e : Line.AxisAt (k.path k.L) Q)

def diagram : Diagram P Q H where
  prim₁ := c.1
  prim₂ := e.1
  path x := (k.f x).2
  cont := k.cont.snd
  meets y := ⟨d.σ y,(d.quotient.fibers _ _).mp (k.arc _).here⟩
  separates x y t et := by
    have h := (d.quotient.fibers (k.f x).2 (k.f y).2).mpr ⟨t,et⟩
    rwa [(k.arc x).here,(k.arc y).here] at h
  interior x hx := d.free _ (by rw [(k.arc x).here]; exact hx)
  left x hx := by
    have r : x=left := Subtype.ext hx
    rw [r,show (k.f left).2=k.path 0 by rw [path,k.pos_zero]]
    exact c.2
  right x hx := by
    have r : x=right := Subtype.ext hx
    rw [r,show (k.f right).2=k.path k.L by rw [path,k.pos_L]]
    exact e.2

variable [ContinuousVAdd Torus H] [T2Space H]
    {W : Type*} [TopologicalSpace W] [CompactSpace W]
    [SimplyConnectedSpace W] [LocallyPathConnectedSpace W] {π : W → H}

theorem full_boundary (cov : IsCoveringMap π) (surj : Function.Surjective π) :
    ∃ (P Q : Rod) (i : Input k.raw),
      i.left.u=rod P ∧ i.right.u=rod Q ∧
      Line.AxisAt (k.path 0) P ∧ Line.AxisAt (k.path k.L) Q ∧ det P Q ≠ 0 ∧
      k.Foot 1 P ∧ k.Foot (-1) Q := by
  obtain ⟨P,c,hP,u,fp⟩ := k.foot (t:=0) (s:=1) (Or.inl ⟨rfl,rfl⟩)
  obtain ⟨Q,e,hQ,v,fq⟩ := k.foot (t:=k.L) (s:=-1) (Or.inr ⟨rfl,rfl⟩)
  have b := (k.diagram u v).independent cov surj
  have m : c.u 0*e.u 1-c.u 1*e.u 0 ≠ 0 := by
    have n : (det P Q:ℝ) ≠ 0 := by exact_mod_cast b
    simpa [hP,hQ,rod,det] using n
  let i : Input k.raw := ⟨c,e,m,fun _ h => ((k.smooth h).1 0 0).contDiffWithinAt,
    fun _ h => ((k.smooth h).1 0 1).contDiffWithinAt,
    fun _ h => ((k.smooth h).1 1 1).contDiffWithinAt,
    fun _ h => (k.smooth h).2.2.contDiffWithinAt,
    fun j _ h => ((k.smooth h).2.1 j).contDiffWithinAt,
    fun _ h => k.definite h⟩
  exact ⟨P,Q,i,hP,hQ,u,v,b,fp,fq⟩

theorem boundary (cov : IsCoveringMap π) (surj : Function.Surjective π) :
    ∃ (P Q : Rod) (i : Input k.raw),
      i.left.u=rod P ∧ i.right.u=rod Q ∧
      Line.AxisAt (k.path 0) P ∧ Line.AxisAt (k.path k.L) Q ∧ det P Q ≠ 0 := by
  obtain ⟨P,Q,i,hP,hQ,u,v,b,_⟩ := k.full_boundary cov surj
  exact ⟨P,Q,i,hP,hQ,u,v,b⟩

end Track

#print axioms Track.full_boundary
#print axioms Track.boundary
end PC3461.Walk
end
