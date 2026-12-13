import DoroPilot.FaithfulQ0
import DoroPilot.ComponentDetection
import DoroPilot.Coprime

/-!
# The zero-3-core theorem, reduced to quasisimple subnormal subgroups

The reduction applies the coprime-normal lemma to each characteristic prime core in the
faithful image. Together with component detection this proves the complete solvable case.
-/

namespace Doro

open Subgroup

/-- Every subnormal p-subgroup of a finite group is contained in its p-core. -/
theorem subnormal_le_primeCore {G : Type*} [Group G] [Finite G] {p : ℕ} {H : Subgroup G}
    (hs : H.IsSubnormal) (hp : IsPGroup p H) : H ≤ primeCore p G := by
  classical
  by_cases ht : H = ⊤
  · subst H
    exact le_primeCore inferInstance hp
  obtain ⟨K, hK, hHK, hlt⟩ := hs.exists_normal_and_le_and_lt_top_of_ne ht
  let := hK
  have hk : H.subgroupOf K ≤ primeCore p K :=
    subnormal_le_primeCore hs.subgroupOf hp.comap_subtype
  have hmap := Subgroup.map_mono (f := K.subtype) hk
  rw [map_subgroupOf_eq_of_le hHK] at hmap
  exact hmap.trans (le_primeCore inferInstance ((isPGroup_primeCore p K).map K.subtype))
termination_by Nat.card G
decreasing_by
  obtain ⟨x, _, hx⟩ := Set.not_subset.mp (SetLike.coe_ssubset_coe.mpr hlt).2
  exact Finite.card_subtype_lt hx

variable {𝔾 V : Type*} [Group 𝔾] [Finite 𝔾] [AddCommGroup V] [Finite V]
  (R : RightRep 𝔾 V) (F : S3Frame 𝔾) (G : Subgroup 𝔾)

/-- In a faithful marked action, the p-cores for p ≠ 3 are central in G and fixed by S. -/
theorem primeCore_le_center_fixed (hG : IsTriality F G) (hGS : G ≤ commS F G)
    (h3 : Char3 V) (ha : Admissible R F G) {v : V} (hρ : R.act F.ρ v = v)
    (hσ : R.act F.σ v = -v) (hcyc : AddSubgroup.closure (Set.range fun g : G => R.act g v) = ⊤)
    (faith : ∀ g ∈ G, (∀ x, R.act g x = x) → g = 1) {p : ℕ} [hprime : Fact p.Prime]
    (hp3 : p ≠ 3) :
    primeCore p G ≤ center G ⊓ (centralizer (S3elts F)).comap G.subtype := by
  let A := (primeCore p G).map G.subtype
  have hAG : A ≤ G := by rintro _ ⟨a, _, rfl⟩; exact a.property
  have hAn (g : 𝔾) (hg : g ∈ G) (a : 𝔾) (ha : a ∈ A) : rc a g ∈ A :=
    characteristic_rc_mem (G.le_normalizer hg) ha
  have hAρ (a : 𝔾) (ha : a ∈ A) : rc a F.ρ ∈ A :=
    characteristic_rc_mem (ρ_mem_nrmG F G hG) ha
  have hAσ (a : 𝔾) (ha : a ∈ A) : rc a F.σ ∈ A :=
    characteristic_rc_mem (σ_mem_nrmG F G hG) ha
  have pA := (isPGroup_primeCore p G).map G.subtype
  obtain ⟨n, hn⟩ := pA.exists_card_dvd_pow
  have hA3 : ¬ 3 ∣ Nat.card A := fun hd =>
    hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hprime.out).mp
      (Nat.prime_three.dvd_of_dvd_pow (hd.trans hn))).symm
  obtain ⟨hS, hcomm⟩ := coprime_normal R A F G hG hGS h3 ha hρ hσ hcyc hA3 hAG hAn hAρ hAσ
  have hcomm' : ⁅A, G⁆ = ⊥ := by
    apply le_bot_iff.mp
    exact fun k hk => faith k (commutator_le_of_le hAG le_rfl hk) (hcomm k hk)
  have hS' : commS F A = ⊥ := by
    apply le_bot_iff.mp
    exact fun k hk => faith k (hAG (commS_le_self F A hAρ hAσ hk)) (hS k hk)
  intro x hx
  have hxA : x.val ∈ A := mem_map_of_mem _ hx
  constructor
  · refine mem_center_iff.mpr fun y => Subtype.ext ?_
    exact mem_centralizer_iff.mp (commutator_eq_bot_iff_le_centralizer.mp hcomm' hxA) y y.property
  · apply mem_centralizer_iff.mpr
    intro s hs
    have hmem : x.val⁻¹ * rc x.val s ∈ commS F A :=
      subset_closure ⟨x, hxA, s, hs, rfl⟩
    rw [hS'] at hmem
    have he : x.val⁻¹ * rc x.val s = 1 := hmem
    unfold rc at he
    calc
      s * x.val = s * x.val * (x.val⁻¹ * (s⁻¹ * x.val * s)) := by rw [he, mul_one]
      _ = x.val * s := by group

/-- Theorem 3.4 provided every quasisimple subnormal subgroup of G acts trivially.
This is the representation-theoretic conclusion of Lemma 3.3. -/
theorem zeroCore_of_components (hG : IsTriality F G) (hGS : G ≤ commS F G)
    (h3 : Char3 V) (ha : Admissible R F G) {v : V} (hρ : R.act F.ρ v = v)
    (hσ : R.act F.σ v = -v) (hcyc : AddSubgroup.closure (Set.range fun g : G => R.act g v) = ⊤)
    (faith : ∀ g ∈ G, (∀ x, R.act g x = x) → g = 1) (hcore : primeCore 3 G = ⊥)
    (hcomp : ∀ H : Subgroup G, H.IsSubnormal → Group.IsPerfect H →
      IsSimpleGroup (H ⧸ center H) → ∀ h : H, ∀ x, R.act h.val.val x = x) : G = ⊥ := by
  let D := center G ⊓ (centralizer (S3elts F)).comap G.subtype
  have hD : D = ⊤ := by
    apply eq_top_of_subnormal_pGroups_and_components D inf_le_left
    · intro p hp P hs hP
      apply (subnormal_le_primeCore hs hP).trans
      by_cases h : p = 3
      · rw [h, hcore]; exact bot_le
      · exact primeCore_le_center_fixed R F G hG hGS h3 ha hρ hσ hcyc faith h
    · intro H hs hperf hsimple g hg
      have he : g.val = 1 := faith _ g.property (hcomp H hs hperf hsimple ⟨g, hg⟩)
      exact (show g = 1 from Subtype.ext he) ▸ D.one_mem
  apply le_bot_iff.mp
  apply hGS.trans
  rw [commS, Subgroup.closure_le]
  rintro _ ⟨g, hg, s, hs, rfl⟩
  have hgD : (⟨g, hg⟩ : G) ∈ D := hD ▸ mem_top _
  have commute : s * g = g * s := mem_centralizer_iff.mp hgD.2 s hs
  change g⁻¹ * (s⁻¹ * g * s) = 1
  rw [mul_assoc s⁻¹ g s, ← commute, inv_mul_cancel_left, inv_mul_cancel]

/-- Unconditional faithful zero-3-core theorem for solvable G. -/
theorem zeroCore_of_solvable [Group.IsSolvable G] (hG : IsTriality F G) (hGS : G ≤ commS F G)
    (h3 : Char3 V) (ha : Admissible R F G) {v : V} (hρ : R.act F.ρ v = v)
    (hσ : R.act F.σ v = -v) (hcyc : AddSubgroup.closure (Set.range fun g : G => R.act g v) = ⊤)
    (faith : ∀ g ∈ G, (∀ x, R.act g x = x) → g = 1) (hcore : primeCore 3 G = ⊥) : G = ⊥ := by
  apply zeroCore_of_components R F G hG hGS h3 ha hρ hσ hcyc faith hcore
  intro H hs hperf hsimple
  have : Nontrivial H := (QuotientGroup.mk'_surjective (center H)).nontrivial
  exact (Group.IsPerfect.not_isSolvable H inferInstance).elim

/-- Kernel form of Theorem 3.4 for any action with solvable permutation image. The
ambient group and G may both be infinite; finiteness of V suffices. -/
theorem kernelZeroCore_of_solvableImage {A W : Type} [Group A] [AddCommGroup W] [Finite W]
    (R : RightRep A W) (F : S3Frame A) (G : Subgroup A) [Group.IsSolvable (G.map R.toPerm)] :
    KernelZeroCoreCase R F G := by
  apply kernelZeroCore_of_faithfulImage
  intro B _ _ R' F' H i hi
  have : Group.IsSolvable H := Group.isSolvable_of_isSolvable_injective hi
  intro hH hHS h3 ha v _ hρ hσ hcyc faith core
  exact zeroCore_of_solvable R' F' H hH hHS h3 ha hρ hσ hcyc faith core

/-- In particular, the kernel form is unconditional when G is solvable. -/
theorem kernelZeroCore_of_solvable {A W : Type} [Group A] [AddCommGroup W] [Finite W]
    (R : RightRep A W) (F : S3Frame A) (G : Subgroup A) [Group.IsSolvable G] :
    KernelZeroCoreCase R F G := by
  have : Group.IsSolvable (G.map R.toPerm) :=
    Group.isSolvable_of_surjective (R.toPerm.subgroupMap_surjective G)
  exact kernelZeroCore_of_solvableImage R F G

end Doro
