import FieldAgreement

/- Distance and section germs are defined relative to the topological orbit interval. A germ may be translated in distance and by a single torus element. -/
open Set Filter Topology BiaxialHorizon
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1550000
noncomputable section
namespace PC3461.Walk
open LensTorus PC3461.Action Polar PC3461.Field Orbit
variable {H : Type*} [TopologicalSpace H] [AddAction Torus H]

variable {a : Data H} {d : Line.Model H} {f g : Segment → ℝ × H} {x y : Segment}

def left : Segment := ⟨-1,by constructor <;> norm_num⟩
def right : Segment := ⟨1,by constructor <;> norm_num⟩

def radial (a : Data H) (d : Line.Model H) (p : H) (n : T) (r : ℝ) :=
  d.σ (a.coord p (r • n))

def Good (a : Data H) (d : Line.Model H) (x : Segment) (p : H) (n : T) (z b : ℝ) :=
  (x.val ∈ Global.J ∧ Straight a p n z ∧ ∃ U ∈ 𝓝 z, InjOn (radial a d p n) U) ∨
    (((x=left ∧ b=1) ∨ (x=right ∧ b= -1)) ∧ z=0 ∧
      ∃ (r : Frame) (P Q : Rod), Axis (a.action.chart p) r P Q ∧ n=r.f)

def Increasing (f : Segment → ℝ × H) (x : Segment) :=
  ∀ᶠ y in 𝓝 x, (x < y → (f x).1 < (f y).1) ∧ (y < x → (f y).1 < (f x).1)

structure Local (a : Data H) (d : Line.Model H) (f : Segment → ℝ × H) (x : Segment) : Prop where
  cont : ContinuousAt f x
  order : Increasing f x
  section_at : ∀ᶠ y in 𝓝 x, d.σ (f y).2 = y
  normal : ∃ (p : H) (n : T) (z b : ℝ) (t : Torus), b^2=1 ∧ Good a d x p n z b ∧
    ∀ᶠ y in 𝓝 x, (f y).2 = t +ᵥ a.coord p ((z+((f y).1-(f x).1)*b) • n)

def shift (c : ℝ) (r : Torus) (f : Segment → ℝ × H) (y : Segment) : ℝ × H :=
  (c+(f y).1,r +ᵥ (f y).2)

namespace Local
variable (j : Local a d f x)
include j

theorem here : d.σ (f x).2 = x := j.section_at.self_of_nhds

theorem congr (e : g =ᶠ[𝓝 x] f) : Local a d g x := by
  obtain ⟨p,n,z,b,t,h,u,w⟩ := j.normal
  refine ⟨j.cont.congr e.symm,?_,?_,p,n,z,b,t,h,u,?_⟩
  · filter_upwards [j.order,e] with y hy ey
    rwa [ey,e.eq_of_nhds]
  · filter_upwards [j.section_at,e] with y hy ey
    rwa [ey]
  filter_upwards [w,e] with y hy ey
  rwa [ey,e.eq_of_nhds]

theorem translate [ContinuousVAdd Torus H] (c : ℝ) (r : Torus) : Local a d (shift c r f) x := by
  obtain ⟨p,n,z,b,t,h,u,w⟩ := j.normal
  refine ⟨(continuousAt_const.add j.cont.fst).prodMk_nhds
    (continuousAt_const.vadd j.cont.snd),?_,?_,p,n,z,b,r+t,h,u,?_⟩
  · filter_upwards [j.order] with y hy
    simpa [shift] using hy
  · filter_upwards [j.section_at] with y hy
    exact ((d.quotient.fibers _ _).mpr ⟨r,rfl⟩).symm.trans hy
  filter_upwards [w] with y hy
  simp only [shift,add_sub_add_left_eq_sub,add_vadd]
  rw [hy]

theorem interior (i : x.val ∈ Global.J) :
    ∃ (p : H) (n : T) (z b : ℝ) (t : Torus), b^2=1 ∧ Straight a p n z ∧
      (∃ U ∈ 𝓝 z, InjOn (radial a d p n) U) ∧
      ∀ᶠ y in 𝓝 x, (f y).2 = t +ᵥ a.coord p ((z+((f y).1-(f x).1)*b) • n) := by
  obtain ⟨p,n,z,b,t,h,u,w⟩ := j.normal
  rcases u with ⟨_,k,m⟩|⟨s,_⟩
  · exact ⟨p,n,z,b,t,h,k,m,w⟩
  rcases s with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact (lt_irrefl _ i.1).elim
  exact (lt_irrefl _ i.2).elim
end Local

#print axioms Local.here
#print axioms Local.congr
#print axioms Local.translate
#print axioms Local.interior
end PC3461.Walk
end
