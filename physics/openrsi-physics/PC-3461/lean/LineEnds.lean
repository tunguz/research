import LineLocal
import LineAxes

/- Both endpoints have primitive connected circle stabilizers. There is no separate effectiveness or orientation assumption at this step. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1350000
noncomputable section
namespace PC3461.Line
variable {X : Type*} [TopologicalSpace X]
open LensTorus Orbit
variable {H : Type*} [TopologicalSpace H] [AddAction Torus H]
    {q : H → X} (h : Action.Quotient q)
    (s : ∀ p, Action.GeneralLocal q p)

variable [T2Space X] [ConnectedSpace X] [CompactSpace X]
include h s

variable [ContinuousVAdd Torus H] [T2Space H] [CompactSpace H]

theorem primitive (l : Lifts X) (w : Lifts H) :
    ∃ (P Q : Rod) (d : LocalData P Q H) (σ : X ≃ₜ Segment), d.σ = σ ∘ q := by
  obtain ⟨σ,e⟩ := present h s l
  obtain ⟨d,r⟩ := transversal_data h s σ
  have im : Function.Surjective (σ ∘ q) := σ.surjective.comp h.topology.surjective
  obtain ⟨x,hx⟩ := im ⟨-1,by constructor <;> norm_num⟩
  obtain ⟨y,hy⟩ := im ⟨1,by constructor <;> norm_num⟩
  obtain ⟨z,hz⟩ := im ⟨0,by constructor <;> norm_num⟩
  have left : (σ (q x)).val = -1 := congrArg Subtype.val hx
  have right : (σ (q y)).val = 1 := congrArg Subtype.val hy
  have m : (σ (q z)).val = 0 := congrArg Subtype.val hz
  have ed := (e x).2 (Or.inl left)
  have ed' := (e y).2 (Or.inr right)
  have eq (u v : H) (k : (σ (q u)).val = (σ (q v)).val) : q u = q v :=
    σ.injective (Subtype.ext k)
  have all (u : H) : q x=q u ∨ q y=q u ∨ FreeAt u := by
    rcases (σ (q u)).property.1.eq_or_lt with p|p
    · exact Or.inl (eq x u (left.trans p))
    rcases (σ (q u)).property.2.eq_or_lt with r|r
    · exact Or.inr (Or.inl (eq y u (right.trans r.symm)))
    exact Or.inr (Or.inr ((e u).1 ⟨p,r⟩))
  obtain ⟨P,kP⟩ := axis h w d ed ed' all
  obtain ⟨Q,kQ⟩ := axis h w d ed' ed fun u => or_left_comm.mp (all u)
  refine ⟨P,Q,⟨d,?_,?_,kP.1,kQ.1,?_,?_⟩,σ,r⟩
  · exact fun t ht => (e z).1 (by rw [m]; constructor <;> norm_num) t (ht z)
  · intro v hv t ht
    rw [r] at hv
    rw [(e v).1 hv t ht]
    exact Eventually.of_forall fun _ => zero_vadd _ _
  · intro v hv
    rw [r] at hv
    exact (same_axis h (eq x v (left.trans hv.symm)) P kP).2
  intro v hv
  rw [r] at hv
  exact (same_axis h (eq y v (right.trans hv.symm)) Q kQ).2

#print axioms primitive
end PC3461.Line
end
