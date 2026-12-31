import Turns.ReversalDecayUniform

/-!
# Constructing the groups by reduction of linear factors

No separation within a group is assumed. The complementary denominator
may contain X, and linear factors with arbitrary nonunit coefficient.
-/
noncomputable section
namespace Turns.Decay.PoleGroup
open scoped PowerSeries Polynomial
open Polynomial

variable {R : Type*} [CommRing R]

def factor (a : R) : R[X] := 1-C a*X

theorem factor_coprime_X (a : R) : IsCoprime (factor a) X :=
  ⟨1,C a,by simp [factor]⟩

theorem factor_coprime {a b : R} (h : IsUnit (a-b)) : IsCoprime (factor a) (factor b) := by
  obtain ⟨c,hc⟩ := h.exists_right_inv
  refine ⟨-C c*C b,C c*C a,?_⟩
  have he := congrArg (C : R →+* R[X]) hc
  rw [map_mul,map_sub,map_one] at he
  unfold factor
  linear_combination he

variable [Nontrivial R]

def ofFactors (P Q : Set R) (hu : ∀ a ∈ P, IsUnit a)
    (hsep : ∀ a ∈ P, ∀ b ∈ Q, IsUnit (a-b)) : PoleGroup R where
  pole := Submonoid.closure (factor '' P)
  away := Submonoid.closure (insert X (factor '' Q))
  lead := by
    intro A hA
    induction hA using Submonoid.closure_induction with
    | mem p hp =>
      obtain ⟨a,ha,rfl⟩ := hp
      unfold factor
      rw [leadingCoeff_sub_of_degree_lt' (by
        rw [degree_one, degree_C_mul_X (hu a ha).ne_zero]
        exact zero_lt_one), leadingCoeff_C_mul_X]
      exact (hu a ha).neg
    | one => simp
    | mul A B _ _ hA hB =>
      rw [leadingCoeff_mul' (hA.mul hB).ne_zero]
      exact hA.mul hB
  base := by
    intro A hA
    rw [← constantCoeff_apply]
    induction hA using Submonoid.closure_induction with
    | mem p hp =>
      obtain ⟨a,ha,rfl⟩ := hp
      simp [factor]
    | one => simp
    | mul A B _ _ hA hB =>
      rw [map_mul]
      exact hA.mul hB
  coprime := by
    intro A hA B hB
    induction hA using Submonoid.closure_induction with
    | one => exact ⟨1,0,by simp⟩
    | mul A A' _ _ hA hA' => exact hA.mul_left hA'
    | mem p hp =>
      obtain ⟨a,ha,rfl⟩ := hp
      induction hB using Submonoid.closure_induction with
      | one => exact ⟨0,1,by simp⟩
      | mul B B' _ _ hB hB' => exact hB.mul_right hB'
      | mem q hq =>
        rcases hq with rfl | ⟨b,hb,rfl⟩
        · exact factor_coprime_X _
        · exact factor_coprime (hsep a ha b hb)

variable {k : Type*} [Field k] (ρ : R →+* k) (hρ : ∀ a, ρ a ≠ 0 → IsUnit a)
    {ξ : k} (hξ : ξ ≠ 0)

def ofResidue : PoleGroup R :=
  ofFactors {a | ρ a = ξ} {b | ρ b ≠ ξ}
    (fun a ha => hρ a (by rw [show ρ a = ξ from ha]; exact hξ))
    (fun a ha b hb => hρ (a-b) (by
      rw [map_sub, sub_ne_zero, show ρ a = ξ from ha]; exact Ne.symm hb))

theorem factor_mem {a : R} (ha : ρ a = ξ) :
    factor a ∈ (ofResidue ρ hρ hξ).pole :=
  Submonoid.subset_closure ⟨a,ha,rfl⟩

theorem factor_away {b : R} (hb : ρ b ≠ ξ) :
    factor b ∈ (ofResidue ρ hρ hξ).away :=
  Submonoid.subset_closure (Or.inr ⟨b,hb,rfl⟩)

theorem X_away : X ∈ (ofResidue ρ hρ hξ).away :=
  Submonoid.subset_closure (Or.inl rfl)

end Turns.Decay.PoleGroup
