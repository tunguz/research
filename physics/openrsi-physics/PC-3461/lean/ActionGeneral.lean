import ActionData

/- Without an orientation, a rank-two orbit can admit a reflection
of its normal line. This intermediate quotient statement retains
the possibility of such a one-sided chart. -/
open Set Filter Topology
set_option autoImplicit false
noncomputable section
namespace PC3461.Action
open LensTorus Orbit
variable {H X : Type*} [TopologicalSpace H] [AddAction Torus H] [TopologicalSpace X]

def GeneralLocal (q : H → X) (p : H) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ h : ℝ → H, h 0 = p ∧
    ((Section q h (Ioo (-ε) ε) ∧
      ∀ r ∈ Ioo (-ε) ε, ∀ t : Torus, t +ᵥ h r = h r → t=0) ∨
      (Section q h (Ico 0 ε) ∧
        ((∃ P : Rod, IsCoprime P.1 P.2 ∧ ∀ t : Torus, t +ᵥ p = p ↔ ∃ s, circle P s=t) ∨
          (∀ t : Torus, t +ᵥ p = p → (2:ℤ) • t=0)) ∧
        ∀ r ∈ Ioo 0 ε, ∀ t : Torus, t +ᵥ h r = h r → t=0))

theorem Local.general {q : H → X} {p : H} (l : Local q p) : GeneralLocal q p := by
  obtain ⟨r,hr,h,h₀,u⟩ := l
  refine ⟨r,hr,h,h₀,?_⟩
  rcases u with j|⟨P,hP,c,k,f⟩
  · exact Or.inl j
  exact Or.inr ⟨c,Or.inl ⟨P,hP,k⟩,f⟩

#print axioms Local.general
end PC3461.Action
end
