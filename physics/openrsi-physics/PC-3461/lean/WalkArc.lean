import WalkRegular

/- Invert an injective radial coordinate, orienting distance consistently with the topological interval. -/
open Set Filter Topology BiaxialHorizon
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1550000
noncomputable section
namespace PC3461.Walk
open LensTorus PC3461.Action Polar PC3461.Field Orbit
variable {H : Type*} [TopologicalSpace H] [AddAction Torus H]

variable {a : Data H} {d : Line.Model H} {f g : Segment → ℝ × H} {x y : Segment}
variable {p : H} {n : T} {l r b z : ℝ}

def Sign (φ : ℝ → Segment) (l r b : ℝ) :=
  (b=1 ∧ StrictMonoOn φ (Icc l r)) ∨ (b= -1 ∧ StrictAntiOn φ (Icc l r))

theorem Sign.square {φ : ℝ → Segment} (h : Sign φ l r b) : b^2=1 := by
  rcases h with ⟨rfl,_⟩|⟨rfl,_⟩ <;> norm_num

theorem Sign.lt {φ : ℝ → Segment} (h : Sign φ l r b) {s t : ℝ}
    (i : s ∈ Icc l r) (j : t ∈ Icc l r) (k : φ s < φ t) : s*b<t*b := by
  rcases h with ⟨rfl,m⟩|⟨rfl,m⟩
  · simpa using (m.lt_iff_lt i j).mp k
  simpa using (m.lt_iff_gt i j).mp k

structure Arc (a : Data H) (d : Line.Model H) (p : H) (n : T) (l r : ℝ) : Prop where
  zero : 0 ∈ Icc l r
  source : ∀ u ∈ Icc l r, u • n ∈ (a.coord p).source
  inj : InjOn (radial a d p n) (Icc l r)
  good : ∀ b, Sign (radial a d p n) l r b → ∀ u ∈ Icc l r,
    Good a d (radial a d p n u) p n u b

namespace Arc
variable (h : Arc a d p n l r)
include h
theorem cont : ContinuousOn (fun y : ℝ => a.coord p (y • n)) (Icc l r) :=
  (a.coord p).continuousOn.comp (by fun_prop) h.source
theorem projection : ContinuousOn (radial a d p n) (Icc l r) :=
  d.quotient.topology.continuous.comp_continuousOn h.cont

theorem parametrization (v : radial a d p n '' Icc l r ∈ 𝓝 x) :
    ∃ f, ∀ᶠ y in 𝓝 x, Local a d f y := by
  let φ := radial a d p n
  let S := φ '' Icc l r
  let u := Function.invFunOn φ (Icc l r)
  have eu (s : ℝ) (hs : s ∈ Icc l r) : u (φ s)=s := h.inj.leftInvOn_invFunOn hs
  have cu := Line.inverse_cont isCompact_Icc h.projection u eu
  have iu : MapsTo u S (Icc l r) := by rintro _ ⟨s,hs,rfl⟩; rwa [eu s hs]
  have inv (s : Segment) (hs : s ∈ S) : φ (u s)=s := by
    obtain ⟨t,ht,rfl⟩ := hs
    rw [eu _ ht]
  have dir : ∃ b, Sign φ l r b := by
    rcases h.projection.strictMonoOn_of_injOn_Icc' (h.zero.1.trans h.zero.2) h.inj with t|t
    · exact ⟨1,Or.inl ⟨rfl,t⟩⟩
    exact ⟨-1,Or.inr ⟨rfl,t⟩⟩
  obtain ⟨b,hb⟩ := dir
  let f := fun x : Segment => (u x*b,a.coord p (u x • n))
  have k (y z : Segment) (hy : y ∈ S) (hz : z ∈ S) (lt : y < z) :
      (f y).1 < (f z).1 := hb.lt (iu hy) (iu hz) (by rwa [inv _ hy,inv _ hz])
  have cf : ContinuousOn f S := (cu.mul continuousOn_const).prodMk (h.cont.comp cu iu)
  refine ⟨f,?_⟩
  filter_upwards [eventually_eventually_nhds.mpr v] with y hy
  have yS : y ∈ S := mem_of_mem_nhds hy
  have m := h.good b hb (u y) (iu yS)
  rw [show radial a d p n (u y) = y from inv _ yS] at m
  refine ⟨cf.continuousAt hy,?_,?_,p,n,u y,b,0,hb.square,m,?_⟩
  · filter_upwards [hy] with z hz using ⟨k y z yS hz,k z y hz yS⟩
  · filter_upwards [hy] with z hz using inv _ hz
  apply Eventually.of_forall
  intro z
  have eq : u y+(u z*b-u y*b)*b = u z := by linear_combination (u z-u y)*hb.square
  simp only [f,eq,zero_vadd]
end Arc

#print axioms Sign.square
#print axioms Sign.lt
#print axioms Arc.cont
#print axioms Arc.projection
#print axioms Arc.parametrization
end PC3461.Walk
end
