import NullVectors

/- A dual basis at the null surface yields the two null contractions and the spatial trace. -/
open Set Matrix Filter Topology BiaxialHorizon
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace PC3461.Null
open PC3461.Field Intrinsic Section
variable {c : Components} {x : Domain}

open AdSGeometry Global

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 500000
set_option maxHeartbeats 2600000
open AdSNormal AdSJet LensBoost
attribute [local instance] iF iF' iG iG'
attribute [local instance] Ricci.i₁ Ricci.i₁' Ricci.i₂ Ricci.i₂'

variable {b : AdSGeometry.Chart} {y : E} {B : Domain → ℝ}
local notation "χ" => Original.args

def dual (c : Components) (x : Domain) : Fin 5 → E :=
  ![M,T,raised c x none,raised c x (some 0),raised c x (some 1)]

namespace Frame
variable (h : Frame b c B y)
include h

theorem eval_dual (u : E) (i : Fin 5) : b.g y (dual c (χ y) i) u = Ricci.coframe i u := by
  apply Null.ext _ (Ricci.coframe i).toLinearMap
  · fin_cases i
    · exact h.here.m T
    · exact h.tt
    · exact h.raise_t none
    · exact h.raise_t (some 0)
    exact h.raise_t (some 1)
  · fin_cases i
    · exact h.here.m M
    · exact h.tm
    · exact h.raise_m none
    · exact h.raise_m (some 0)
    exact h.raise_m (some 1)
  intro k
  fin_cases i
  · exact h.here.m _
  · exact (h.tz k).trans (r_z k).symm
  · change b.g y (raised c (χ y) none) (Z k) = ξ (Z k)
    rw [h.raise_z]
    cases k <;> [rfl; skip]
    rename_i i
    fin_cases i <;> rfl
  · change b.g y (raised c (χ y) (some 0)) (Z k) = θ (Z k)
    rw [h.raise_z]
    cases k <;> [rfl; skip]
    rename_i i
    fin_cases i <;> rfl
  change b.g y (raised c (χ y) (some 1)) (Z k) = η (Z k)
  rw [h.raise_z]
  cases k <;> [rfl; skip]
  rename_i i
  fin_cases i <;> rfl

theorem pair : Ricci.Dual (b.g y) Ricci.basis (dual c (χ y)) := by
  intro u
  simp only [h.eval_dual,Ricci.decompose]

theorem contract {Λ : ℝ} (e : Ricci.EinsteinAt Λ b y) (u w : E) :
    Ricci.R b y T u M w + Ricci.R b y M u T w +
      trace c (χ y) (fun i j => Ricci.R b y (Z i) u (Z j) w)=Λ*b.g y u w := by
  rw [← e.2 _ _ h.pair]
  have k (i : Idx) : Ricci.R b y (Z i) u (raised c (χ y) i) w =
      ∑ j, (c.g (χ y))⁻¹ i j * Ricci.R b y (Z i) u (Z j) w := by
    simp only [raised,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  rw [Ricci.contraction,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,
    Fin.sum_univ_succ,Fin.sum_univ_one]
  change _ = Ricci.R b y T u M w + (Ricci.R b y M u T w +
    (Ricci.R b y (Z none) u (raised c (χ y) none) w +
      (Ricci.R b y (Z (some 0)) u (raised c (χ y) (some 0)) w +
        Ricci.R b y (Z (some 1)) u (raised c (χ y) (some 1)) w)))
  rw [← add_assoc,k,k,k,trace,Fintype.sum_option,Fin.sum_univ_two]
end Frame

#print axioms Frame.eval_dual
#print axioms Frame.pair
#print axioms Frame.contract
end PC3461.Null
end
