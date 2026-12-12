import WalkTrack

/- Compute all angular and radial components directly from the section, using one-sided tangents at its endpoints. -/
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

def tangent (s : ℝ) :=
  derivWithin ((a.coord (k.path s)).symm ∘ k.path) I s

def raw : Raw :=
  ⟨k.L,fun s => a.G (k.path s) 0 0 0,fun s => a.G (k.path s) 0 0 1,
    fun s => a.G (k.path s) 0 1 1,fun s => a.h (k.path s) 0 (k.tangent s),
    fun s => a.B (k.path s) 0⟩

theorem gram (t : ℝ) (i j : Fin 2) :
    k.raw.H.gram t i j = a.G (k.path t) 0 i j := by
  have q := a.sym (k.path t) 0 (a.action.chart _).at_zero
  fin_cases i <;> fin_cases j
  · rfl
  · rfl
  · exact q _ _
  rfl

theorem represent (ht : t ∈ I) :
    ∃ (p : H) (n : T) (z b : ℝ) (w : Torus), b^2=1 ∧ Good a d (k.pos t) p n z b ∧
      ∀ᶠ y in 𝓝[I] t, k.path y = w +ᵥ a.coord p ((z+(y-t)*b) • n) := by
  obtain ⟨p,n,z,b,w,h,u,v⟩ := (k.arc (k.pos t)).normal
  refine ⟨p,n,z,b,w,h,u,?_⟩
  filter_upwards [(k.inverse t ht).tendsto.eventually v,self_mem_nhdsWithin] with y hy ey
  change k.path y = w +ᵥ a.coord p ((z+(k.ρ (k.pos y)-k.ρ (k.pos t))*b) • n) at hy
  rwa [k.forward ht,k.forward ey] at hy

theorem read [ContinuousVAdd Torus H] (ht : t ∈ I)
    {r : ℝ → ℝ} (hr : HasDerivAt r b t)
    (m : r t • n ∈ (a.coord p).source)
    (e : ∀ᶠ y in 𝓝[I] t, k.path y = w +ᵥ a.coord p (r y • n)) :
    (∀ i j, k.raw.H.gram t i j = a.G p (r t • n) i j) ∧
    (∀ i, k.raw.beta t i = a.B p (r t • n) i) ∧
    k.raw.radial t = b*a.h p (r t • n) n := by
  have ep := e.self_of_nhdsWithin ht
  have j : Rel a p (k.path t) (r t • n) 0 w :=
    ⟨m,(a.action.chart _).at_zero,ep.symm.trans (a.action.chart _).center.symm⟩
  refine ⟨fun i l => (k.gram _ i l).trans (j.gram _ _),j.form,?_⟩
  let f (x : ℝ) := r x • n
  have dt := ((j.smooth.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
    (f:=f) t (hr.smul_const n))
  have eq : (a.coord (k.path t)).symm ∘ k.path =ᶠ[𝓝[I] t]
      Field.shift a p (k.path t) w ∘ f := by
    filter_upwards [e] with y hy
    rw [Function.comp_apply,hy]
    rfl
  have ds : k.tangent t = D a p (k.path t) w (r t • n) (b • n) :=
    (eq.derivWithin_eq (eq.self_of_nhdsWithin ht)).trans
      (dt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc k.positive _ ht))
  change a.h _ 0 (k.tangent t) = _
  rw [ds,j.covector,map_smul,smul_eq_mul]

end Track

#print axioms Track.gram
#print axioms Track.represent
#print axioms Track.read
end PC3461.Walk
end
