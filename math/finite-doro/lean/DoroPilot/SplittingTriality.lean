import DoroPilot.SimpleTrialityClassification

/-!
# Splitting automorphisms of period three on a perfect centerless group

The commuting-automorphism calculation follows Laffey and Pettet, in Lemmas 2.1–2.2 of
Deaconescu, Silberberg and Walls, *On commuting automorphisms of groups* (2002).
It rules out a pair of disjoint rotation orbits of minimal normal factors without
using a classification or a nilpotency theorem about splitting automorphisms.
-/

namespace Doro
open Subgroup
open scoped commutatorElement

variable {B : Type*} [Group B]

private theorem commuting_transfer (a : MulAut B) (hc : ∀ x, Commute x (a x)) (x y : B) :
    ⁅a x,y⁆ = ⁅x,a y⁆ := by
  have h (u v : B) : (a u)⁻¹ * v⁻¹ * a u * v = u⁻¹ * (a v)⁻¹ * u * a v := by
    have eq := (hc (u*v⁻¹)).eq
    rw [map_mul, map_inv] at eq
    calc
      (a u)⁻¹ * v⁻¹ * a u * v =
          (a u)⁻¹ * u⁻¹ * (u * v⁻¹ * (a u * (a v)⁻¹)) * (a v * v) := by group
      _ = u⁻¹ * (a u)⁻¹ * (a u * (a v)⁻¹ * (u * v⁻¹)) * (v * a v) := by
        rw [eq, (hc u).inv_inv.symm.eq, (hc v).eq]
      _ = u⁻¹ * (a v)⁻¹ * u * a v := by group
  simpa [commutatorElement_def] using h x⁻¹ y⁻¹

/-- On a perfect centerless group a commuting automorphism is the identity. -/
theorem commutingAut_eq_one_of_perfect [Group.IsPerfect B] (hz : center B = ⊥)
    (a : MulAut B) (hc : ∀ x, Commute x (a x)) : a = 1 := by
  ext x
  have transfer := commuting_transfer a hc
  have hcomm (u v : B) : Commute (x⁻¹ * a x) ⁅u,v⁆ := by
    obtain ⟨y,rfl⟩ := a.surjective u
    have he := transfer (x*y) v
    rw [map_mul, commutatorElement_mul_left_eq_conj_mul,
      commutatorElement_mul_left_eq_conj_mul, transfer x v, transfer y v] at he
    have cancel := mul_right_cancel he
    change _ * _ = _ * _
    rw [transfer y v]
    calc
      x⁻¹ * a x * ⁅y,a v⁆ = x⁻¹ * (a x * ⁅y,a v⁆ * (a x)⁻¹) * a x := by group
      _ = ⁅y,a v⁆ * (x⁻¹ * a x) := by rw [cancel]; group
  have all : commutator B ≤ centralizer {x⁻¹ * a x} := by
    apply Subgroup.commutator_le.mpr
    intro u _ v _
    exact Subgroup.mem_centralizer_singleton_iff.mpr (hcomm u v).symm
  rw [Group.IsPerfect.commutator_eq_top] at all
  have hm : x⁻¹ * a x ∈ center B := Subgroup.mem_center_iff.mpr fun y =>
    (Subgroup.mem_centralizer_singleton_iff.mp (all (mem_top y))).eq
  rw [hz] at hm
  exact inv_mul_eq_one.mp hm |>.symm

/-- The norm identity on every element makes a splitting automorphism commuting. -/
theorem commuting_of_splitting (a : MulAut B) (h : ∀ x, x * a x * a (a x) = 1) :
    ∀ x, Commute x (a x) := by
  intro x
  have f := h x
  have g := congrArg Inv.inv (h x⁻¹)
  simp only [map_inv, mul_inv_rev, inv_inv, inv_one] at g
  have q : a (a x) = (x * a x)⁻¹ := eq_inv_of_mul_eq_one_right f
  rw [q] at g
  change x * a x = a x * x
  calc
    x * a x = (x * a x) * ((x * a x)⁻¹ * (a x * x)) := by rw [g, mul_one]
    _ = a x * x := by group

/-- No nontrivial finite perfect centerless group admits the order-three splitting identity. -/
theorem false_of_splitting_perfect [Finite B] [Nontrivial B] [Group.IsPerfect B]
    (hz : center B = ⊥) (a : MulAut B) (h : ∀ x, x * a x * a (a x) = 1) : False := by
  obtain rfl := commutingAut_eq_one_of_perfect hz a (commuting_of_splitting a h)
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hp : IsPGroup 3 B := fun x => ⟨1, by simpa [pow_succ] using h x⟩
  exact hp.bot_lt_center.ne' hz

end Doro
