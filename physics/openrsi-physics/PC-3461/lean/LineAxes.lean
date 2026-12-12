import LineCharacter

/- A one-sided reflection or a finite stabilizer would leave a doubled primitive character trivial on all stabilizers. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1350000
noncomputable section
namespace PC3461.Line
variable {X : Type*} [TopologicalSpace X]
open LensTorus Orbit
variable {H : Type*} [TopologicalSpace H] [AddAction Torus H]
    {q : H → X} (h : Action.Quotient q)

def Kills (P : Rod) (y : H) :=
  ∀ t : Torus, t +ᵥ y = y → (2:ℤ) • character P t = 0

omit [TopologicalSpace H] in
theorem kills_exception {x : H} (e : ∀ t : Torus, t +ᵥ x=x → (2:ℤ) • t=0)
    (P : Rod) : Kills P x := by
  intro t ht
  rw [← map_zsmul,e t ht,map_zero]

include h in
theorem same_kill {x y : H} (he : q x = q y) (P : Rod) (a : Kills P x) : Kills P y := by
  obtain ⟨s,rfl⟩ := (h.fibers _ _).mp he
  intro t e
  rw [← add_vadd,add_comm,add_vadd] at e
  apply a
  simpa only [neg_vadd_vadd] using congrArg (fun a => (-s) +ᵥ a) e

omit [TopologicalSpace H] in
theorem one_character {y : H} (b : EdgeAt y) : ∃ P : Rod, IsCoprime P.1 P.2 ∧ Kills P y := by
  rcases b with ⟨P,c,e⟩|t
  · refine ⟨P,c,fun z hz => ?_⟩
    obtain ⟨u,rfl⟩ := (e z).mp hz
    rw [character_circle,show det P P = 0 by unfold det; ring,zero_smul,smul_zero]
  exact ⟨(1,0),isCoprime_one_left,kills_exception t _⟩

variable [ContinuousVAdd Torus H] [CompactSpace H] [T2Space H]
include h

theorem axis (l : Lifts H) (d : Interval H)
    {x y : H} (a : EdgeAt x) (b : EdgeAt y)
    (e : ∀ z, q x=q z ∨ q y=q z ∨ FreeAt z) : ∃ P, AxisAt x P := by
  rcases a with a|a
  · exact a
  obtain ⟨P,cp,hp⟩ := one_character b
  exfalso
  refine globally_nontrivial l d cp (fun z => ?_)
  rcases e z with h₁|h₂|h₃
  · exact same_kill h h₁ P (kills_exception a P)
  · exact same_kill h h₂ P hp
  intro t ht
  rw [h₃ _ ht,map_zero,smul_zero]

#print axioms kills_exception
#print axioms same_kill
#print axioms one_character
#print axioms axis
end PC3461.Line
end
