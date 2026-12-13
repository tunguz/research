import TauCeti.GroupTheory.SpecificGroups.CFSG.BasicProperties.Suzuki
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Group
import Mathlib.Tactic.FinCases

/-!
# A single involution class in every Suzuki entry

TauCeti proves that the Borel has trivial normal core and supplies the rank-one
Bruhat decomposition. Every nonidentity element therefore has a conjugate
of the form w b, with b in the Borel. If w b is an involution then w b w
is again in the Borel, forcing the unipotent factor of b to vanish. The
Weyl element inverts the torus, whose elements all have square roots.
-/

namespace Doro.Imported

open TauCeti TauCeti.Suzuki

private abbrev SzField (m : ℕ) := GaloisField 2 (2 * m + 1)

private theorem torus_weyl (m : ℕ) (κ : (SzField m)ˣ) :
    torus m κ * weyl m = weyl m * torus m κ⁻¹ := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  simp only [Units.val_mul, coe_weyl, coe_torus]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.diagonal_apply, inv_pow, mul_comm]

private theorem square_root (m : ℕ) (κ : (SzField m)ˣ) :
    ∃ r : (SzField m)ˣ, r * r = κ := by
  obtain ⟨a, ha⟩ := Finite.surjective_of_injective (frobenius_inj (SzField m) 2) κ.val
  change a ^ 2 = κ.val at ha
  rw [pow_two] at ha
  have h : a ≠ 0 := by
    intro e
    exact κ.ne_zero (ha.symm.trans (by rw [e, zero_mul]))
  exact ⟨Units.mk0 a h, Units.ext ha⟩

private theorem suzuki_weyl_borel {m : ℕ} (b : suzukiGroup m)
    (hb : b ∈ borelSubgroupOf m) (h : weylOf m * b * (weylOf m * b) = 1) :
    IsConj (weylOf m * b) (weylOf m) := by
  have he : weyl m * b.val * weyl m = b.val⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [mul_assoc (weyl m * _)]
    exact congrArg Subtype.val h
  have hb' : b.val ∈ borelSubgroup m := hb
  obtain ⟨κ, c, d, ht⟩ := mem_borelSubgroup.mp hb'
  have htu : weyl m * unipotent m c d * weyl m ∈ borelSubgroup m := by
    have hk : torus m κ ∈ borelSubgroup m :=
      mem_borelSubgroup.mpr ⟨κ, 0, 0, by rw [unipotent_zero_zero, mul_one]⟩
    have he' : weyl m * unipotent m c d * weyl m = torus m κ * b.val⁻¹ := by
      rw [← he, ← mul_assoc, ← mul_assoc, torus_weyl, mul_assoc (weyl m) (torus m κ⁻¹),
        ← ht, map_inv, inv_mul_cancel_left]
    rw [he']
    exact mul_mem hk (inv_mem hb')
  obtain ⟨rfl, rfl⟩ := (weyl_mul_unipotent_mul_weyl_mem_borelSubgroup_iff m).mp htu
  rw [unipotent_zero_zero, mul_one] at ht
  obtain ⟨a, rfl⟩ := square_root m κ
  refine isConj_iff.mpr ⟨⟨_, torus_mem_suzukiGroup m a⟩, Subtype.ext ?_⟩
  change torus m a * (weyl m * b.val) * (torus m a)⁻¹ = weyl m
  rw [← ht, map_mul, ← mul_assoc, torus_weyl, map_inv, mul_assoc (weyl m),
    inv_mul_cancel_left, mul_inv_cancel_right]

private theorem suzuki_conjugate_weyl {m : ℕ} (hm : m ≠ 0) (x : suzukiGroup m)
    (hx : orderOf x = 2) : IsConj x (weylOf m) := by
  have hn : ¬ ∀ g : suzukiGroup m, g * x * g⁻¹ ∈ borelSubgroupOf m := by
    intro h
    have hcore : x ∈ (borelSubgroupOf m).normalCore := h
    rw [normalCore_borelSubgroupOf, Subgroup.mem_bot, ← orderOf_eq_one_iff, hx] at hcore
    contradiction
  obtain ⟨g, hg⟩ := not_forall.mp hn
  obtain ⟨u, hu, v, hv, he⟩ := DoubleCoset.mem_doubleCoset.mp
    ((mem_borelSubgroupOf_or_mem_doubleCoset m hm _).resolve_left hg)
  have eq : MulAut.conj (u⁻¹ * g) x = weylOf m * (v * u) := by
    rw [MulAut.conj_apply, mul_inv_rev, inv_inv]
    calc
      _ = u⁻¹ * (g * x * g⁻¹) * u := by group
      _ = _ := by rw [he]; group
  have hs : weylOf m * (v * u) * (weylOf m * (v * u)) = 1 := by
    have hx2 := pow_orderOf_eq_one x
    rw [hx] at hx2
    rw [← pow_two, ← eq, ← map_pow, hx2, map_one]
  exact (isConj_iff.mpr ⟨u⁻¹ * g, eq⟩).trans
    (suzuki_weyl_borel _ ((borelSubgroupOf m).mul_mem hv hu) hs)

private theorem suzuki_transport {B : Type} [Group B] {m : ℕ} (hm : m ≠ 0)
    (e : B ≃* suzukiGroup m) (x y : B) (hx : orderOf x = 2) (hy : orderOf y = 2) : IsConj x y := by
  have cx := suzuki_conjugate_weyl hm (e x) ((e.orderOf_eq _).trans hx)
  have cy := suzuki_conjugate_weyl hm (e y) ((e.orderOf_eq _).trans hy)
  have h : IsConj (e.symm (e x)) (e.symm (e y)) := e.symm.toMonoidHom.map_isConj (cx.trans cy.symm)
  simpa only [e.symm_apply_apply] using h

/-- Every pair of involutions in a Suzuki group on the classification list is conjugate. -/
theorem suzuki_involutions_conjugate (m : ℕ) (hv : (LieTypeIndex.suzuki m).Valid) :
    ∀ x y : ValidLieTypeIndex.Group ⟨.suzuki m,hv⟩, orderOf x = 2 → orderOf y = 2 → IsConj x y := by
  have hm : m ≠ 0 := by
    simpa [LieTypeIndex.valid_iff, LieTypeIndex.inStandardRange_iff,
      LieTypeIndex.isDuplicateRepresentative_iff, Nat.one_le_iff_ne_zero] using hv
  unfold ValidLieTypeIndex.Group
  rw [ValidLieTypeIndex.steinberg_suzuki]
  exact suzuki_transport hm (SuzukiLieIndex.groupEquivSuzukiGroup m hv)

end Doro.Imported
