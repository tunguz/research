import IntrinsicMetric

/- A genuine local diffeomorphism into the original atlas realizes the proper-distance coefficients around every point of every free orbit. -/
open Set Matrix Filter Topology BiaxialHorizon
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1850000
noncomputable section
namespace PC3461.Intrinsic
open PC3461.Field PC3461.Action LensTorus Polar Section Walk
variable {H : Type*} [TopologicalSpace H] [AddAction Torus H]
variable {a : Data H} {d : Line.Model H} {k : Track a d}
    {p q : H} {b s t z : ℝ} {w r : Torus} {n v : T} {x : Domain}
    {A : MetricAtlas H} {Λ : ℝ} {F : H → ℝ}

def orbitPoint (k : Track a d) (r : Torus) (x : Domain) :=
  (r+LensLattice.reduce x.1) +ᵥ k.path x.2

structure Coordinates (A : MetricAtlas H) (k : Track a d) (r : Torus)
    (x : Domain) (q : H) (f : Domain → T) : Prop where
  inside : f x ∈ (A.coord q).source
  point : ∀ᶠ y in 𝓝 x, A.coord q (f y) = orbitPoint k r y
  smooth : ContDiffAt ℝ ∞ f x
  rank : Function.Bijective (fderiv ℝ f x)
  components : Match (pull (A.g q) (A.h q) f) k.raw x

variable [ContinuousVAdd Torus H] [T2Space H]

theorem coordinates (B : MetricAtlas.Rechart A a) (k : Track a d) (r : Torus)
    (ht : t ∈ Ioo 0 k.L) :
    ∃ f, Coordinates A k r (0,t) (r +ᵥ k.path t) f := by
  obtain ⟨p,n,z,b,w,hb,h,rep,j⟩ := k.inner ht
  let q := r +ᵥ k.path t
  let x : Domain := (0,t)
  let C := parameter t z b
  let f := localMap a p q n (r+w) t z b
  have pe : C x = (0,z) := by simp [C,x,parameter]
  have anchor : Rel a p q ((C x).2 • n) 0 (r+w+LensLattice.reduce x.1) := by
    rw [pe]
    refine ⟨h.self_of_nhds.inside,(a.action.chart _).at_zero,?_⟩
    have ee : k.path t = w +ᵥ a.coord p (z • n) := by simpa using rep.self_of_nhds
    simp only [x,map_zero,add_zero,add_vadd,← ee]
    exact (a.action.chart q).center.symm
  have rel : ∀ᶠ y in 𝓝 x, Rel a p q ((C y).2 • n) (f y)
      (r+w+LensLattice.reduce y.1) :=
    (show ContinuousAt C x by unfold C parameter; fun_prop).eventually
      (rel_near (x:=C x) anchor)
  have o : ∀ᶠ y in 𝓝 x, Horizontal a p ((C y).2 • n) n := by
    have m : Tendsto (fun y => (C y).2) (𝓝 x) (𝓝 z) := by
      simpa [pe] using (show Continuous C by unfold C parameter; fun_prop).snd.tendsto x
    exact m.eventually h
  have i : f x ∈ (a.coord q).source := rel.self_of_nhds.target
  have sm : ContDiffAt ℝ ∞ f x := smooth rel.self_of_nhds
  have D := B.regular q i
  have rank_f : Function.Bijective (fderiv ℝ f x) :=
    bijective rel.self_of_nhds o.self_of_nhds hb
  have v : Tendsto Prod.snd (𝓝 x) (𝓝 t) := continuous_snd.tendsto x
  refine ⟨B.φ q ∘ f,B.range q i,?_,D.1.comp x sm,?_,?_⟩
  · filter_upwards [rel,v.eventually rep] with y ey ry
    change (A.coord q ∘ B.φ q) (f y) = _
    rw [← B.chart q ey.target,← ey.eq,orbitPoint,ry,← add_vadd]
    rw [add_right_comm]
    rfl
  · rw [fderiv_comp x (D.1.differentiableAt (by simp)) (sm.differentiableAt (by simp))]
    exact D.2.comp rank_f
  filter_upwards [rel,o,v.eventually j,v.eventually (isOpen_Ioo.eventually_mem ht)]
    with y ey oy jy my
  exact ⟨(k.definite my).2,metric ey oy B hb jy.1,form ey B jy.2.1 jy.2.2⟩

#print axioms coordinates
end PC3461.Intrinsic
end
