import OrbitRods

/- The local orbit statement uses an arbitrary presentation of
the quotient topology. The sections take values in the original
manifold and record exactly which stabilizer occurs. -/
open Set Filter Topology
set_option autoImplicit false
noncomputable section
namespace PC3461.Action
open LensTorus Orbit

variable {H X : Type*} [TopologicalSpace H] [AddAction Torus H] [TopologicalSpace X]

structure Quotient (q : H → X) : Prop where
  topology : Topology.IsQuotientMap q
  fibers : ∀ y z, q y = q z ↔ ∃ t : Torus, t +ᵥ y = z

def Section (q : H → X) (h : ℝ → H) (s : Set ℝ) : Prop :=
  ContinuousOn h s ∧ InjOn (q ∘ h) s ∧
    ∀ u : Set ℝ, IsOpen u → IsOpen ((q ∘ h) '' (s ∩ u))

def Local (q : H → X) (p : H) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ h : ℝ → H, h 0 = p ∧
    ((Section q h (Ioo (-ε) ε) ∧
      ∀ r ∈ Ioo (-ε) ε, ∀ t : Torus, t +ᵥ h r = h r → t=0) ∨
    ∃ P : Rod, IsCoprime P.1 P.2 ∧ Section q h (Ico 0 ε) ∧
      (∀ t : Torus, t +ᵥ p = p ↔ ∃ s, circle P s = t) ∧
      ∀ r ∈ Ioo 0 ε, ∀ t : Torus, t +ᵥ h r = h r → t=0)

theorem Section.continuous {q : H → X} {h : ℝ → H} {s : Set ℝ}
    (a : Quotient q) (b : Section q h s) : ContinuousOn (q ∘ h) s :=
  a.topology.continuous.comp_continuousOn b.1

#print axioms Section.continuous
end PC3461.Action
end
