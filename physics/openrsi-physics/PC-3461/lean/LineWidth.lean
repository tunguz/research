import LineChart
import LineBetween

/- A finite sum of absolute differences of cuts detects nearby points and is additive along simple arcs. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1350000
noncomputable section
namespace PC3461.Line
variable {X : Type*} [TopologicalSpace X]

def Boxes (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ x : X, ∃ (f : ℝ → X) (a b : ℝ), Patch f a b ∧ f '' Icc a b ∈ 𝓝 x

structure Width (X : Type*) [TopologicalSpace X] where
  d : X → X → ℝ
  cont : Continuous (fun z : X × X => d z.1 z.2)
  nonneg : ∀ x y, 0 ≤ d x y
  zero : ∀ x, d x x = 0
  symm : ∀ x y, d x y = d y x
  detect : ∀ x, ∀ᶠ y in 𝓝 x, x ≠ y → 0 < d x y
  add : ∀ (f : ℝ → X) {a b t : ℝ}, ContinuousOn f (Icc a b) → InjOn f (Icc a b) →
     t ∈ Icc a b → d (f a) (f t) + d (f t) (f b) = d (f a) (f b)

theorem Boxes.width [CompactSpace X] [T2Space X] (k : Boxes X) (h : Lifts X) :
    Nonempty (Width X) := by
  classical
  have z (x : X) : ∃ c : Cut X, ∃ U : Set X, x ∈ U ∧ IsOpen U ∧ InjOn c.f U := by
    obtain ⟨f,a,b,p,u⟩ := k x
    obtain ⟨c,e⟩ := p.cut h
    obtain ⟨U,hU,o,m⟩ := mem_nhds_iff.mp u
    refine ⟨c,U,m,o,?_⟩
    intro y hy z hz eq
    obtain ⟨t,ht,rfl⟩ := hU hy
    obtain ⟨s,hs,rfl⟩ := hU hz
    rw [e _ ht,e _ hs] at eq
    exact congrArg f ((unit_strict p.lt).injective eq)
  choose c U m o n using z
  obtain ⟨s,co⟩ := isCompact_univ.elim_finite_subcover U o
    (fun x _ => mem_iUnion.mpr ⟨x,m x⟩)
  let d (x y : X) := ∑ i ∈ s, |(c i).f x - (c i).f y|
  refine ⟨⟨d,?_,?_,?_,?_,?_,?_⟩⟩
  · exact continuous_finsetSum s (fun i _ =>
      (((c i).cont.comp continuous_fst).sub ((c i).cont.comp continuous_snd)).abs)
  · exact fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  · intro x; simp [d]
  · intro x y; exact Finset.sum_congr rfl fun _ _ => abs_sub_comm _ _
  · intro x
    obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp (co (mem_univ x))
    filter_upwards [(o i).mem_nhds hx] with y hy
    intro hn
    exact Finset.sum_pos' (fun _ _ => abs_nonneg _)
      ⟨i,hi,abs_pos.mpr (sub_ne_zero.mpr (fun e => hn (n i hx hy e)))⟩
  · intro f a b t cf hf ht
    unfold d
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => (c i).add cf hf ht)

theorem Boxes.arcs [PreconnectedSpace X] [T2Space X] (k : Boxes X) (x y : X) : Arc x y := by
  apply everywhere _ x y
  intro z
  obtain ⟨f,a,b,p,u⟩ := k z
  have m := mem_of_mem_nhds u
  filter_upwards [u] with w hw
  obtain ⟨t,ht,rfl⟩ := m
  obtain ⟨s,hs,rfl⟩ := hw
  rcases le_total t s with h|h
  · have sub := Icc_subset_Icc ht.1 hs.2
    exact ⟨t,s,f,h,p.cont.mono sub,p.inj.mono sub,rfl,rfl⟩
  have sub := Icc_subset_Icc hs.1 ht.2
  exact Arc.flip ⟨s,t,f,h,p.cont.mono sub,p.inj.mono sub,rfl,rfl⟩

#print axioms Boxes.width
#print axioms Boxes.arcs
end PC3461.Line
end
