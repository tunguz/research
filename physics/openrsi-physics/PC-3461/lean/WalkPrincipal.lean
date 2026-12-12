import WalkCover

/- Interior germs from the actual differential of the orbit action and a unit normal. -/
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

variable [T2Space H] [ContinuousVAdd Torus H]

theorem interior_good (u : dot n n=1) (o : ∀ v, dot n (velocity (a.coord p) v)=0)
    (r₀ : 0 ∈ Icc l r) (src : ∀ x ∈ Icc l r, x • n ∈ (a.coord p).source)
    (fr : ∀ x ∈ Ioo l r, Line.FreeAt (a.coord p (x • n)))
    (inj : InjOn (radial a d p n) (Ioo l r)) (hz : z ∈ Ioo l r) :
    Good a d (radial a d p n z) p n z b := by
  refine Or.inl ⟨middle a d _ (fr z hz),?_,Ioo l r,isOpen_Ioo.mem_nhds hz,inj⟩
  filter_upwards [isOpen_Ioo.mem_nhds hz] with y hy
  have m := Ioo_subset_Icc_self hy
  exact ⟨src y m,a.unit_speed p n (src y m) u,
    fun v => (conserve a p n (fun t ht =>
      src _ (ordConnected_Icc.uIcc_subset r₀ m ht)) v).trans (o v),fr y hy⟩

theorem principal_piece (a : Data H) (d : Line.Model H) (p : H) (f : Line.FreeAt p) :
    ∃ g, ∀ᶠ y in 𝓝 (d.σ p), Local a d g y := by
  obtain ⟨n,r,u,o,k⟩ := principal_tube (a.action.chart p) (rank _ f) f
  have B : Icc (-r/2) (r/2) ⊆ Metric.ball (0:ℝ) r := by
    rw [Real.ball_eq_Ioo]
    rintro y ⟨l,h⟩
    constructor <;> linarith [k.pos]
  have inj : InjOn (radial a d p n) (Icc (-r/2) (r/2)) := by
    intro x hx y hy e
    obtain ⟨t,ht⟩ := (d.quotient.fibers _ _).mp e
    exact (k.unique t x y (B hx) (B hy) ht).2
  have src (x : ℝ) (hx : x ∈ Icc (-r/2) (r/2)) : x • n ∈ (a.coord p).source :=
    k.source (B hx)
  have fr (x : ℝ) (hx : x ∈ Ioo (-r/2) (r/2)) : Line.FreeAt (a.coord p (x • n)) := by
    intro t ht
    have s := B (Ioo_subset_Icc_self hx)
    exact (k.unique t x x s s ht).1
  have z : (0:ℝ) ∈ Icc (-r/2) (r/2) := by constructor <;> linarith [k.pos]
  have c : Arc a d p n (-r/4) (r/4) := by
    have S : Icc (-r/4) (r/4) ⊆ Ioo (-r/2) (r/2) := by
      rintro y ⟨l,h⟩
      constructor <;> linarith [k.pos]
    have v := S.trans Ioo_subset_Icc_self
    exact ⟨by constructor <;> linarith [k.pos],fun x hx => src x (v hx),inj.mono v,
      fun _ _ _ hy => interior_good u o z src fr (inj.mono Ioo_subset_Icc_self) (S hy)⟩
  exact c.inner (by linarith [k.pos]) (by linarith [k.pos])

#print axioms interior_good
#print axioms principal_piece
end PC3461.Walk
end
