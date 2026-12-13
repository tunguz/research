-- Adapted from AxiomMath/CFSG under Apache-2.0. Source files are cited below.
import CFSG.Sporadic.Schreier.TitsInvCheck
import CFSG.Sporadic.Schreier.TitsCentral

/-!
# Two involution classes in the derived permutation group

This is the Sylow conjugacy argument from AxiomMath CFSG at b74053fd,
`Sporadic.Schreier.TitsInv`, restricted to the involution covering result.
The description of conjugation on Sylow subgroups comes from
`LieType.Chevalley.SylowOpposition` at the same revision.
The certificate `titsClass_check` covers one Sylow 2-subgroup. The classes
need not be proved distinct, nor their centralizers computed.
-/

noncomputable section

namespace Doro.Imported.Tits

open CFSG.Sporadic.Schreier.Tits
open CFSG.Certificates CFSG.Certificates.Native CFSG.Monster.B.Co2 CFSG.Monster.B.Co2.Native
  CFSG.Certificates.ChainArrays

open scoped Pointwise

theorem coe_smul_sylow_eq_map {G : Type*} [Group G] {p : ℕ} (g : G) (P : Sylow p G) :
    ((g • P : Sylow p G) : Subgroup G) = (P : Subgroup G).map (MulAut.conj g).toMonoidHom := by
  ext x
  rw [Sylow.coe_subgroup_smul, Subgroup.mem_smul_pointwise_iff_exists, Subgroup.mem_map]
  rfl

section GroupTheory

variable {G : Type*} [Group G]

theorem exists_conj_mem_sylow [Finite G] {p : ℕ} [Fact p.Prime] (P : Sylow p G) {x : G}
    (hx : IsPGroup p (Subgroup.zpowers x)) : ∃ g : G, g * x * g⁻¹ ∈ (P : Subgroup G) := by
  obtain ⟨Q, hQ⟩ := hx.exists_le_sylow
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G P Q
  have hmem : x ∈ ((g • P : Sylow p G) : Subgroup G) := hQ (Subgroup.mem_zpowers x)
  rw [coe_smul_sylow_eq_map] at hmem
  obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.1 hmem
  refine ⟨g⁻¹, ?_⟩
  rw [← hyx, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  simpa [mul_assoc] using hy

theorem isPGroup_zpowers_of_orderOf_two {x : G} (hx : orderOf x = 2) :
    IsPGroup 2 (Subgroup.zpowers x) :=
  IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hx, pow_one])

end GroupTheory

def titsTInv : Equiv.Perm (Fin 1755) := wordIn 13 titsT titsTWord

theorem titsTInv_rep :
    Rep 1755 titsTArr titsTInv :=
  rep_wordArr_titsT titsInv_check.1

theorem titsTInv_mem_titsD : titsTInv ∈ titsD :=
  wordIn_titsT_mem_titsD _

def titsZD : titsD := ⟨titsZ, titsZ_mem_titsD⟩

def titsTD : titsD := ⟨titsTInv, titsTInv_mem_titsD⟩

theorem rep_conjArr {g x : Array ℕ} {u v : Equiv.Perm (Fin 1755)} (hg : Rep 1755 g u)
    (hgi : isInvA 1755 g (invCand 1755 g) = true) (hx : Rep 1755 x v) :
    Rep 1755 (conjArr g x) (u * v * u⁻¹) :=
  rep_compA (rep_compA hg hx) (rep_inv_of_isInvA hg hgi)

theorem titsInvCert_facts
    {bw : Bool × List ℤ} (h : bw ∈ titsInvCert) :
    lettersOK 13 bw.2 = true ∧ isInvA 1755 (wordArr 1755 titsDerivedArrs bw.2)
      (invCand 1755 (wordArr 1755 titsDerivedArrs bw.2)) = true := by
  have := List.all_eq_true.1 titsClass_check.1 bw h
  simpa [Bool.and_eq_true] using this

theorem titsS_involution_conj
    {s : Equiv.Perm (Fin 1755)} (hs : s ∈ titsS) (h2 : s * s = 1)
    (h1 : s ≠ 1) : ∃ g ∈ titsD, g * titsZ * g⁻¹ = s ∨ g * titsTInv * g⁻¹ = s := by
  have hsQ : s ∈ titsQS.originalSubgroup := by rw [titsQS_facts.2.2.1]; exact hs
  obtain ⟨a, ha, hp⟩ := all5_spec titsS_chainArrays (by norm_num : 0 < 4)
    titsLocalChains_check.2.1 (by show (finList 1755 titsSBase).length = 5; simp [finList,
      titsCentral_check.1]) titsClass_check.2 hsQ
  rw [(eqA_iff (rep_compA ha ha) rep_idA).2 h2,
    (show eqA 1755 a (idA 1755) = false from Bool.eq_false_iff.2 fun e =>
      h1 (eq_of_eqA ha rep_idA e))] at hp
  simp only [Bool.not_true, Bool.false_or, anyEq, List.any_eq_true, titsInvConj,
    List.mem_map] at hp
  obtain ⟨_, ⟨bw, hbw, rfl⟩, hac⟩ := hp
  obtain ⟨hl, hinv⟩ := titsInvCert_facts hbw
  have hw := rep_wordArr_titsT hl
  refine ⟨wordIn 13 titsT bw.2, wordIn_titsT_mem_titsD _, ?_⟩
  cases hb : bw.1
  · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hac
    exact Or.inr (eq_of_eqA ha (rep_conjArr hw hinv titsTInv_rep) hac).symm
  · simp only [hb, ↓reduceIte] at hac
    exact Or.inl (eq_of_eqA ha (rep_conjArr hw hinv titsZ_rep) hac).symm

theorem isConj_of_conj {g : Equiv.Perm (Fin 1755)} (hg : g ∈ titsD) {y : titsD}
    {x : Equiv.Perm (Fin 1755)} (hx : x ∈ titsD) (h : g * y * g⁻¹ = x) :
    IsConj y ⟨x, hx⟩ :=
  isConj_iff.2 ⟨⟨g, hg⟩, Subtype.ext (by simpa using h)⟩

theorem titsD_involution_conj
    (x : titsD) (h2 : orderOf x = 2) :
    IsConj titsZD x ∨ IsConj titsTD x := by
  obtain ⟨g, hg⟩ := exists_conj_mem_sylow titsSylow (isPGroup_zpowers_of_orderOf_two h2)
  rw [coe_titsSylow, Subgroup.mem_subgroupOf] at hg
  have hx2 : x * x = 1 := by rw [← sq, ← h2]; exact pow_orderOf_eq_one x
  have hx1 : x ≠ 1 := fun h => by rw [h, orderOf_one] at h2; exact absurd h2 (by norm_num)
  have hy2 : ((g * x * g⁻¹ : titsD) : Equiv.Perm (Fin 1755)) *
      ((g * x * g⁻¹ : titsD) : Equiv.Perm (Fin 1755)) = 1 := by
    rw [← Subgroup.coe_mul]
    have : g * x * g⁻¹ * (g * x * g⁻¹) = 1 := by
      calc _ = g * (x * x) * g⁻¹ := by group
        _ = 1 := by rw [hx2, mul_one, mul_inv_cancel]
    rw [this, Subgroup.coe_one]
  have hy1 : ((g * x * g⁻¹ : titsD) : Equiv.Perm (Fin 1755)) ≠ 1 := fun h => by
    have : g * x * g⁻¹ = 1 := Subtype.ext h
    apply hx1
    calc x = g⁻¹ * (g * x * g⁻¹) * g := by group
      _ = 1 := by rw [this, mul_one, inv_mul_cancel]
  obtain ⟨c, hc, hzt⟩ := titsS_involution_conj hg hy2 hy1
  have hconj : IsConj (g * x * g⁻¹) x := isConj_iff.2 ⟨g⁻¹, by group⟩
  rcases hzt with h | h
  · exact Or.inl ((isConj_of_conj hc (y := titsZD) (g * x * g⁻¹).2 h).trans hconj)
  · exact Or.inr ((isConj_of_conj hc (y := titsTD) (g * x * g⁻¹).2 h).trans hconj)

end Doro.Imported.Tits
