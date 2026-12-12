import WalkData

/- The rank-two orbits are exactly the open interval and both ends have actual weight-one disks. -/
open Set Filter Topology BiaxialHorizon
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1550000
noncomputable section
namespace PC3461.Walk
open LensTorus PC3461.Action Polar PC3461.Field Orbit
variable {H : Type*} [TopologicalSpace H] [AddAction Torus H]

variable {a : Data H} {d : Line.Model H} {f g : Segment → ℝ × H} {x y : Segment}

variable {p : H} {P : Rod} {n : T}

theorem direction_nonzero (c : IsCoprime P.1 P.2) : direction P ≠ 0 := by
  intro e
  have l : P.1=0 := by exact_mod_cast (show (P.1 : ℝ)=0 from congrArg Prod.fst e)
  have r : P.2=0 := by exact_mod_cast (show (P.2 : ℝ)=0 from congrArg Prod.snd e)
  obtain ⟨a,b,h⟩ := c
  simp [l,r] at h

variable [T2Space H] [ContinuousVAdd Torus H]
theorem axis_rank (c : Line.AxisAt p P) (r : Normal p) :
    ¬Function.Injective (velocity r.chart) := by
  intro h
  apply direction_nonzero c.1
  apply h
  rw [map_zero,r.kernel]
  intro t
  rw [flow_rod]
  exact (c.2 _).mpr ⟨_,rfl⟩

theorem middle (a : Data H) (d : Line.Model H) (p : H) (f : Line.FreeAt p) :
    (d.σ p).val ∈ Global.J := by
  have n : ¬ ((d.σ p).val = -1 ∨ (d.σ p).val = 1) := by
    intro w
    obtain ⟨P,h⟩ := d.end_axis p w
    exact axis_rank h (a.action.chart p) (rank _ f)
  exact ⟨(d.σ p).property.1.lt_of_ne fun e => n (Or.inl e.symm),
    (d.σ p).property.2.lt_of_ne fun e => n (Or.inr e)⟩

variable [PreconnectedSpace H]
theorem singular (a : Data H) (d : Line.Model H) (p : H)
    (h : (d.σ p).val = -1 ∨ (d.σ p).val = 1) :
    ∃ (r : Frame) (P Q : Rod), Axis (a.action.chart p) r P Q := by
  obtain ⟨P,hP⟩ := d.end_axis p h
  have k := axis_rank hP (a.action.chart p)
  exact (a.action.isotropy _ (a.action.singular_oriented _ k)).resolve_left (fun z => k z.1)

#print axioms direction_nonzero
#print axioms axis_rank
#print axioms middle
#print axioms singular
end PC3461.Walk
end
