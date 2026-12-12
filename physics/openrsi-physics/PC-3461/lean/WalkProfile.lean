import WalkPoles

/- The coefficients are smooth and angular positivity follows from rank two of the actual Killing fields. -/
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

variable [ContinuousVAdd Torus H]

theorem smooth (ht : t ∈ J) :
    (∀ i j, ContDiffAt ℝ ∞ (fun y => k.raw.H.gram y i j) t) ∧
    (∀ i, ContDiffAt ℝ ∞ (fun y => k.raw.beta y i) t) ∧ ContDiffAt ℝ ∞ k.raw.radial t := by
  obtain ⟨p,n,z,b,w,_,s,_,j⟩ := k.inner ht
  let f (y : ℝ) := (z+(y-t)*b) • n
  have cf : ContDiffAt ℝ ∞ f t := by unfold f; fun_prop
  have src : f t ∈ (a.coord p).source := by simpa [f] using s.self_of_nhds.inside
  refine ⟨fun i l => ((Data.smooth_G src i l).comp t cf).congr_of_eventuallyEq ?_,
    fun i => ((Data.smooth_B src i).comp t cf).congr_of_eventuallyEq ?_,?_⟩
  · filter_upwards [j] with y hy using hy.1 i l
  · filter_upwards [j] with y hy using hy.2.1 i
  have d : ContDiffAt ℝ ∞ (fun y => b*a.h p (f y) n) t :=
    contDiffAt_const.mul (((a.smooth_h p _ src).comp t cf).clm_apply contDiffAt_const)
  exact d.congr_of_eventuallyEq (j.mono fun _ i => i.2.2)

omit [ContinuousVAdd Torus H] in
theorem free (ht : t ∈ J) : Line.FreeAt (k.path t) :=
  d.free _ (by rw [k.project]; exact k.middle ht)

variable [T2Space H]

theorem definite (ht : t ∈ J) : 0<k.raw.g11 t ∧ 0<k.raw.det t := by
  let p := k.path t
  let M := V (a.coord p) 0
  let A := a.g p 0
  let u := M (radians 0)
  let v := M (radians 1)
  have m : Function.Injective M := rank (a.action.chart p) (k.free ht)
  have i : u ≠ 0 := fun e =>
    (show radians 0 ≠ 0 by simp [radians,Real.pi_ne_zero]) (m (e.trans (map_zero M).symm))
  have c : 0 < A u u := a.positive p 0 (a.action.chart p).at_zero u i
  have y : A u u • v - A u v • u ≠ 0 := by
    intro e
    have k : A u u • radians 1=A u v • radians 0 := by
      apply m
      rw [map_smul,map_smul]
      exact sub_eq_zero.mp e
    have q := congrArg Prod.snd k
    simp [radians,Real.pi_ne_zero,c.ne'] at q
  have j : 0<A (A u u • v - A u v • u) (A u u • v - A u v • u) :=
    a.positive p 0 (a.action.chart p).at_zero _ y
  have e : A v u = A u v := a.sym p 0 (a.action.chart p).at_zero v u
  simp only [map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul,e] at j
  refine ⟨c,?_⟩
  change 0<A u u*A v v-(A u v)^2
  apply pos_of_mul_pos_right _ c.le
  nlinarith only [j]

end Track

#print axioms Track.smooth
#print axioms Track.free
#print axioms Track.definite
end PC3461.Walk
end
