import DoroIntegration.Inner

/-! An abelian image of the outer group with kernel of order prime to three
suffices. This includes field and diagram projections with a small diagonal
kernel. The argument needs no assumption about preservation of a pinning. -/

namespace Doro.Imported

open CFSG.ComponentClassification.OuterAutomorphisms
open scoped commutatorElement

variable {B C : Type} [Group B] [Group C] {A : Type*} [Group A]

theorem entry_of_outer_map (e : B ≃* C) (φ : Outer C →* A)
    (ab : ∀ a b : A, a * b = b * a) (hk : ¬ 3 ∣ Nat.card φ.ker) : Entry B := by
  right
  intro r s hr he t _
  let R := MulAut.congr e r
  let S := MulAut.congr e s
  let π := QuotientGroup.mk' (inner C)
  have hR : ⁅S,R⁆ = R := by
    unfold R S
    rw [← map_commutatorElement, he]
  have hr3 : R ^ 3 = 1 := by
    unfold R
    rw [← map_pow, pow_succ, pow_two, hr, map_one]
  have hmem : π R ∈ φ.ker := by
    rw [MonoidHom.mem_ker, ← hR, map_commutatorElement, map_commutatorElement]
    exact commutatorElement_eq_one_iff_mul_comm.mpr (ab _ _)
  let x : φ.ker := ⟨π R, hmem⟩
  have hx : x ^ 3 = 1 := Subtype.ext (show π R ^ 3 = 1 by rw [← map_pow, hr3, map_one])
  have hx1 : orderOf x = 1 := by
    rcases (Nat.dvd_prime Nat.prime_three).mp (orderOf_dvd_of_pow_eq_one hx) with h|h
    · exact h
    · exact (hk (h ▸ orderOf_dvd_natCard x)).elim
  have hi : R ∈ inner C := (QuotientGroup.eq_one_iff R).mp
    (congrArg Subtype.val (orderOf_eq_one_iff.mp hx1))
  obtain ⟨g,hg⟩ := hi
  have hh : MulAut.conj (e.symm g) = r := by
    apply (MulAut.congr e).injective
    rw [congr_conj, e.apply_symm_apply]
    exact hg
  rw [← hh]
  exact (isConj_iff.mpr ⟨_,rfl⟩).symm

theorem ringAut_prod_comm (K : Type) [Field K] [Finite K] (n : ℕ)
    (a b : RingAut K × Multiplicative (ZMod n)) : a * b = b * a :=
  Prod.ext (CFSG.RankThree.PartOne.OutStructure.ringAut_comm K a.1 b.1) (mul_comm a.2 b.2)

end Doro.Imported
