import OrbitCover

/- A global choice of representatives is a consequence of local
sections on the orbit interval. Joining two local choices uses one
constant torus translation on the right half of the joined interval. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace PC3461.Orbit
open LensTorus Global

variable {H : Type*} [TopologicalSpace H] [AddAction Torus H]

structure Interval (H : Type*) [TopologicalSpace H] [AddAction Torus H] where
  σ : H → Segment
  fibers : ∀ y z, σ y = σ z ↔ ∃ t : Torus, t +ᵥ y = z
  lifts : ∀ x, ∃ U ∈ 𝓝 x, ∃ f : Segment → H, ContinuousOn f U ∧ ∀ y ∈ U, σ (f y) = y

namespace Interval
variable (h : Interval H) [ContinuousVAdd Torus H]

def HasLift (S : Set Segment) :=
  ∃ f : Segment → H, ContinuousOn f S ∧ ∀ y ∈ S, h.σ (f y) = y

omit [ContinuousVAdd Torus H] in
theorem restrict {X Y : Set Segment} (hxy : X ⊆ Y) (hY : h.HasLift Y) : h.HasLift X := by
  obtain ⟨f,cf,ef⟩ := hY
  exact ⟨f,cf.mono hxy,fun _ hy => ef _ (hxy hy)⟩

theorem extend {x y : Segment} (hu : h.HasLift (uIcc x y))
    (hl : h.HasLift (Iic x)) : h.HasLift (Iic y) := by
  rcases le_total y x with hy|hy
  · exact h.restrict (Iic_subset_Iic.mpr hy) hl
  rw [uIcc_of_le hy] at hu
  obtain ⟨f,cf,ef⟩ := hl
  obtain ⟨g,cg,eg⟩ := hu
  obtain ⟨t,et⟩ := (h.fibers (g x) (f x)).mp
    ((eg _ (left_mem_Icc.mpr hy)).trans (ef _ self_mem_Iic).symm)
  let w (z : Segment) := if z ≤ x then f z else t +ᵥ g z
  have a : EqOn w f (Iic x) := fun z hz => ite_eq_left hz
  have b : EqOn w (fun z => t +ᵥ g z) (Icc x y) := by
    intro z hz
    rcases hz.1.eq_or_lt with e|lt
    · subst z
      exact (a self_mem_Iic).trans et.symm
    exact ite_eq_right lt.not_ge
  have ca : ContinuousOn w (Iic x) := cf.congr a
  have cb : ContinuousOn w (Icc x y) := (continuousOn_const.vadd cg).congr b
  have sub : Iic y ⊆ Iic x ∪ Icc x y := by
    intro z hz
    rcases le_total z x with e|e
    · exact Or.inl e
    exact Or.inr ⟨e,hz⟩
  refine ⟨w,(ca.union_of_isClosed cb isClosed_Iic isClosed_Icc).mono sub,fun z hz => ?_⟩
  rcases sub hz with e|e
  · rw [a e,ef _ e]
  exact ((h.fibers (g z) (w z)).mpr ⟨t,(b e).symm⟩).symm.trans (eg _ e)

theorem transversal : ∃ f : Segment → H, Continuous f ∧ Function.RightInverse f h.σ := by
  have : PreconnectedSpace Segment := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  let R (x y : Segment) := h.HasLift (Iic x) → h.HasLift (Iic y)
  have loc (x) : ∀ᶠ y in 𝓝 x, R x y ∧ R y x := by
    obtain ⟨U,hu,f,cf,ef⟩ := h.lifts x
    filter_upwards [ordConnectedComponent_mem_nhds.mpr hu] with y hy
    have lift := h.restrict (mem_ordConnectedComponent.mp hy) ⟨f,cf,ef⟩
    exact ⟨h.extend lift,h.extend (by rwa [uIcc_comm])⟩
  let l : Segment := ⟨-1,by constructor <;> norm_num⟩
  let r : Segment := ⟨1,by constructor <;> norm_num⟩
  have a : h.HasLift (Iic l) := by
    obtain ⟨U,hu,f,cf,ef⟩ := h.lifts l
    refine h.restrict (Y := U) ?_ ⟨f,cf,ef⟩
    intro z hz
    rw [le_antisymm (show z ≤ l from hz) (show l ≤ z from z.property.1)]
    exact mem_of_mem_nhds hu
  obtain ⟨f,cf,ef⟩ := PreconnectedSpace.induction₂' R loc ⟨fun _ _ _ i j => j ∘ i⟩ l r a
  have b (x : Segment) : x ∈ Iic r := x.property.2
  exact ⟨f,continuousOn_univ.mp (cf.mono (fun x _ => b x)),fun x => ef _ (b x)⟩

#print axioms extend
#print axioms transversal
end Interval
end PC3461.Orbit
end
