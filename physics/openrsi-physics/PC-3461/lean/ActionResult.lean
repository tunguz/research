import ActionGeneral
import ActionReturn

/- The local quotient theorem without any orientation assumption.
At a rank-two orbit a possible reflection yields a half-interval
and the stabilizer has order two. At a rank-one orbit it is
automatically a primitive circle with weight-one disk action. -/
open Set Filter Topology Metric
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
namespace PC3461.Action
open LensTorus
variable {H X : Type*} [TopologicalSpace H] [AddAction Torus H] [TopologicalSpace X]
  [ContinuousVAdd Torus H] [T2Space H] [PreconnectedSpace H] {q : H → X}
  {p : H} {a : Normal p} {n : T}

theorem RankTwo.exceptional (d : RankTwo a n) (g : Geometry H) (h : Quotient q)
    {s : Torus} (hs : s +ᵥ p=p) (ns : s ≠ 0) : GeneralLocal q p := by
  obtain ⟨r,hr,m,ret,o⟩ := d.fold g h
  let F := a.chart ∘ line n
  have inc (x : ℝ) (hx : x ∈ Ico 0 r) : x ∈ ball 0 r := by
    simpa [mem_ball,Real.norm_eq_abs,abs_of_nonneg hx.1] using hx.2
  refine ⟨r,hr,F,by simp [F,a.center],Or.inr ⟨⟨?_,?_,?_⟩,Or.inr (d.torsion g),?_⟩⟩
  · exact a.chart.continuousOn.comp (line n).continuous.continuousOn (fun x hx => m (inc x hx))
  · intro x hx y hy eq
    obtain ⟨t,ht⟩ := (h.fibers _ _).mp eq
    rcases ret t x (inc x hx) y (inc y hy) ht with e|e
    · exact e.2
    linarith [hx.1,hy.1]
  · intro U u
    let V := ball (0:ℝ) r ∩ (abs ⁻¹' U)
    have v : IsOpen V := isOpen_ball.inter (u.preimage continuous_abs)
    have e : (q ∘ F) '' (Ico 0 r ∩ U) = (q ∘ F) '' V := by
      ext y
      constructor
      · rintro ⟨x,⟨hx,hu⟩,rfl⟩
        exact ⟨x,⟨inc x hx,show |x| ∈ U by rwa [abs_of_nonneg hx.1]⟩,rfl⟩
      rintro ⟨x,⟨hx,hu⟩,rfl⟩
      refine ⟨|x|,⟨⟨abs_nonneg _,by simpa [mem_ball,Real.norm_eq_abs] using hx⟩,hu⟩,?_⟩
      rcases le_total 0 x with pos|neg
      · rw [abs_of_nonneg pos]
      rw [abs_of_nonpos neg]
      exact ((h.fibers _ _).mpr ⟨s,d.reflect g hs ns (m hx)⟩).symm
    rw [e]
    exact o V v inter_subset_left
  intro x hx t ht
  have j := inc x ⟨hx.1.le,hx.2⟩
  rcases ret t x j x j ht with e|e
  · exact e.1
  linarith [hx.1]

theorem general_local_slice (h : Quotient q) (g : Geometry H) (p : H) : GeneralLocal q p := by
  let a := g.chart p
  by_cases o : Oriented a
  · exact (local_slice h g p o).general
  have i : Function.Injective (velocity a.chart) :=
    by_contra fun j => o (g.singular_oriented a j)
  obtain ⟨n,u,m,t⟩ := unit_transverse a i
  have d : RankTwo a n := ⟨u,m,t⟩
  unfold Oriented at o
  push Not at o
  obtain ⟨s,hs,k⟩ := o
  have ns : s ≠ 0 := by
    intro e
    apply k
    refine ⟨a.metric _ hs,?_⟩
    intro x y z
    rw [e,a.R_zero,a.R_zero,a.R_zero]
  exact d.exceptional g h hs ns

#print axioms RankTwo.exceptional
#print axioms general_local_slice
end PC3461.Action
end
