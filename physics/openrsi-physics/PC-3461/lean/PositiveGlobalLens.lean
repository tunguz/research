import PositiveGlobalIntrinsic
import PositiveGlobalScale

/-! Recover the actual lens space, its two primitive periods, deck group
and full period lattice in the resized profile coordinates. No nonzero
twist assumption or preferred choice of signs of the two rods is used. -/
open Set Matrix Filter Topology BiaxialHorizon
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
namespace PC3461.PositiveGlobal
open PC3461.Bridge PC3461.Field LensTorus Polar Walk Orbit Global AdSGeometry
variable {H : Type*} [TopologicalSpace H] [AddAction Torus H]
    {a : Data H} {d : Line.Model H} {k : Track a d} {Λ t : ℝ}

def time (k : Track a d) (x : Segment) :=
  k.raw.distance (back k.raw.b x.val)
def index (k : Track a d) (t : ℝ) :=
  k.raw.volume t / half k.raw.b - 1

variable (g : Gauge k Λ)
include g

theorem at_time (x : Segment) :
    time k x ∈ Icc 0 k.L ∧ index k (time k x) = x.val := by
  have h := g.regular.interval_nonempty
  have hp := half_pos h
  obtain ⟨i,e⟩ := g.i.geometry.covers (back_closed h x.property)
  refine ⟨i,?_⟩
  rw [index,time,e,back]
  field_simp
  ring

theorem clock (ht : t ∈ Icc 0 k.L) :
    ∃ x : Segment, time k x=t ∧ x.val=index k t := by
  have h : k.raw.volume t ∈ Icc 0 k.raw.b := by
    rw [← g.i.geometry.closed_image]
    exact mem_image_of_mem _ ht
  have hp := half_pos g.regular.interval_nonempty
  have i : index k t ∈ I := by
    unfold index
    constructor
    · linarith [div_nonneg h.1 hp.le]
    have h2 : k.raw.volume t / half k.raw.b ≤ 2 := by
      rw [div_le_iff₀ hp]
      unfold half
      linarith [h.2]
    linarith
  have e : back k.raw.b (index k t) = k.raw.volume t := by
    unfold back index
    field_simp
    ring
  refine ⟨⟨_,i⟩,?_,rfl⟩
  change k.raw.distance (back k.raw.b (index k t))=t
  rw [e,g.i.geometry.inverse ht]

theorem path_cont : Continuous (fun x : Segment => k.path (time k x)) := by
  have c : Continuous (time k) := g.i.geometry.inverse_cont.comp_continuous
    (show Continuous (fun x : Segment => back k.raw.b x.val) by
      unfold back; fun_prop) fun x => back_closed g.regular.interval_nonempty x.property
  exact k.path_cont.comp_continuous c fun x => (at_time g x).1

def timed : Diagram g.P g.Q H where
  prim₁ := g.l.1
  prim₂ := g.r.1
  path x := k.path (time k x)
  cont := path_cont g
  meets y := by
    obtain ⟨x,e,_⟩ := clock g (k.ran (d.σ y))
    refine ⟨x,(d.quotient.fibers _ _).mp ?_⟩
    rw [k.project,e,k.back]
  separates x y t ht := by
    have e := (d.quotient.fibers _ _).mpr ⟨t,ht⟩
    rw [k.project,k.project] at e
    have eq := congrArg k.ρ e
    rw [k.forward (at_time g x).1,k.forward (at_time g y).1] at eq
    exact Subtype.ext ((at_time g x).2.symm.trans ((congrArg (index k) eq).trans
      (at_time g y).2))
  interior x hx := k.free (g.i.geometry.inside (back_open g.regular.interval_nonempty hx))
  left x hx := by
    rw [time,hx,back_left,g.i.geometry.at_left]
    exact g.l.2
  right x hx := by
    rw [time,hx,back_right,g.i.geometry.at_right]
    exact g.r.2

def axes (g : Gauge k Λ) (P : Rod) :=
  rod k.raw.b (basis g.M g.orientation (vector P))

def profile (g : Gauge k Λ) : OrbitData :=
  resize k.raw.b (change g.M g.i.data)

theorem axes_regular :
    RegularAxis (-1) 1 (-1) (profile g) (axes g g.P) ∧
    RegularAxis (-1) 1 1 (profile g) (axes g g.Q) := by
  constructor
  · exact rod_change g.regular (by norm_num : (-1:ℝ) ∈ I)
      (by rw [back_left]; exact g.regular.determinant_zero.1)
      (by rw [back_left]; exact g.axis_l)
  exact rod_change g.regular (by norm_num : (1:ℝ) ∈ I)
      (by rw [back_right]; exact g.regular.determinant_zero.2)
      (by rw [back_right]; exact g.axis_r)

structure Model (g : Gauge k Λ) where
  s : Slice g.P g.Q H
  path : ∀ x : Segment, s.path x = k.path (time k x)
  n : ℕ
  [nz : NeZero n]
  u : (ZMod n)ˣ
  φ : H ≃ₜ Horizon u
  order : (det g.P g.Q).natAbs = n
  deck_group : (turns g.P g.Q).ker = deck u
  periods : Orbit.periods g.P g.Q = LensLattice.lattice u
  glued : Glued s u φ

attribute [instance] Model.nz

theorem model [T2Space H] [ContinuousVAdd Torus H]
    {W : Type*} [TopologicalSpace W] [CompactSpace W] [SimplyConnectedSpace W]
    [LocallyPathConnectedSpace W] {π : W → H}
    (cov : IsCoveringMap π) (surj : Function.Surjective π) : Nonempty (Model g) := by
  let s : Slice g.P g.Q H := ⟨timed g,(k.diagram g.l g.r).independent cov surj⟩
  obtain ⟨n,nz,ord,u,⟨ker,lat,f,gl⟩,_⟩ := Orbit.classify s
  exact ⟨⟨s,fun _ => rfl,n,u,f,ord,ker,lat,gl⟩⟩

namespace Model
variable {g} (o : Model g)

theorem topology (x : H) :
    Nonempty (FundamentalGroup H x ≃* Multiplicative (ZMod o.n)) :=
  Line.fundamental o.φ x

theorem carried (ht : t ∈ Icc 0 k.L) (w : Torus) :
    o.φ (turns g.P g.Q w +ᵥ k.path t) = orbit o.u (rotateS w (initial (index k t))) := by
  obtain ⟨x,hx,e⟩ := clock g ht
  have h := o.glued.1 x
  rw [o.path,hx,e] at h
  exact o.glued.2 w _ _ h

theorem lattice (v : Vec) :
    (∃ y ∈ LensLattice.periods, rod k.raw.b (basis g.M g.orientation y) = v) ↔
    ∃ z ∈ LensLattice.lattice o.u, z.1 • axes g g.P + z.2 • axes g g.Q = v := by
  have m (z : ℝ × ℝ) : mix g.P g.Q z ∈ LensLattice.periods ↔ z ∈ LensLattice.lattice o.u := by
    rw [← o.periods]
    exact (mix_reduce g.P g.Q z).congr_left
  have l (z : ℝ × ℝ) : rod k.raw.b (basis g.M g.orientation (mix g.P g.Q z)) =
      z.1 • axes g g.P + z.2 • axes g g.Q := by
    rw [mix,map_add,map_smul,map_smul]
    ext i
    fin_cases i <;> simp [axes,rod]
    ring
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨z,rfl⟩ := mix_surj o.s.independent y
    exact ⟨z,(m z).mp hy,(l z).symm⟩
  rintro ⟨z,hz,rfl⟩
  exact ⟨mix g.P g.Q z,(m z).mpr hz,l z⟩

end Model
#print axioms axes_regular
#print axioms model
#print axioms Model.topology
#print axioms Model.carried
#print axioms Model.lattice
end PC3461.PositiveGlobal
end
