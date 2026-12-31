import Turns.CubeClassification
import Turns.Identity

/-!
# The three normal forms for the cubic Ising identity

At any fixed multiplier, existence for rules with a common internal action is
equivalent to existence in one of three explicit families. This equivalence
does not presuppose an exclusion result for any family.
-/

namespace Turns.Cube

open Centralizer (Mat GL₂)
open Permutation (D)
open Walk (IsingIdentity rule cyclicTurns)

/-- Independent invertible changes of basis preserve the formal series identity. -/
theorem gauge_identity_iff (μ : ℂ) (P : Ray → GL₂) (T : Walk.Blocks ℂ) :
    IsingIdentity μ (Walk.gauge P T) ↔ IsingIdentity μ T := by
  rw [Walk.identity_iff, Walk.identity_iff, Walk.matches_gauge_iff]

/-- The gauge closure of the common-action class has exactly the same attainable
Ising identities as the three families. -/
theorem ising_iff (μ : ℂ) :
    (∃ T : Walk.Blocks ℂ, (∃ P : Ray → GL₂, CommonAction (Walk.gauge P T)) ∧
      IsingIdentity μ T) ↔ ∃ T, NormalRule T ∧ IsingIdentity μ T := by
  constructor
  · rintro ⟨T, h, hm⟩
    obtain ⟨Q, hQ⟩ := (gauge_iff T).mp h
    exact ⟨_, hQ, (gauge_identity_iff μ Q T).mpr hm⟩
  · rintro ⟨T, h, hm⟩
    refine ⟨T, ⟨1, ?_⟩, hm⟩
    have he : Walk.gauge 1 T = T := by
      funext u v
      simp [Walk.gauge]
    rw [he]
    exact h.common

/-- Explicit alternatives for the pressure itself, at the original multiplier. -/
theorem classify_ising (μ : ℂ) :
    (∃ T, CommonAction T ∧ IsingIdentity μ T) ↔
    (∃ a c b x y w : ℂ, IsingIdentity μ
      (rule (a • (1 : Mat)) (c • (1 : Mat)) (Spin.turn b x y w))) ∨
    (∃ A C M, IsingIdentity μ (rule A C (fun _ _ => M))) ∨
    (∃ A C M : Mat, A.IsDiag ∧ C.IsDiag ∧
      IsingIdentity μ (rule A C (cyclicTurns M (D * M * D)))) := by
  simp only [Walk.identity_iff]
  rw [matches_iff]
  constructor
  · rintro ⟨T, h, hm⟩
    rcases h with ⟨a,c,b,x,y,w,rfl⟩ | ⟨A,C,M,rfl⟩ | ⟨A,C,M,hA,hC,rfl⟩
    · exact .inl ⟨a,c,b,x,y,w,hm⟩
    · exact .inr (.inl ⟨A,C,M,hm⟩)
    · exact .inr (.inr ⟨A,C,M,hA,hC,hm⟩)
  · rintro (⟨a,c,b,x,y,w,hm⟩ | ⟨A,C,M,hm⟩ | ⟨A,C,M,hA,hC,hm⟩)
    · exact ⟨_, .inl ⟨a,c,b,x,y,w,rfl⟩, hm⟩
    · exact ⟨_, .inr (.inl ⟨A,C,M,rfl⟩), hm⟩
    · exact ⟨_, .inr (.inr ⟨A,C,M,hA,hC,rfl⟩), hm⟩

end Turns.Cube
