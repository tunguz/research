import DoroIntegration.E6Fusion
import DoroIntegration.AdjointModel
import CFSG.LieType.AlgebraicGroups.RationalInnerDiagonal
import CFSG.LieType.Chevalley.LangAdjointDiagonalLift
import CFSG.LieType.Chevalley.OrdinaryEOuterOrder
import CFSG.Adapters.TauCetiExceptional.MinusculeBridgeE

/-! # Diagonal fusion for odd E₆

The rational conjugator to a torus need not belong to the finite simple
group. The commutator of this conjugator with a rational diagonal element
does belong to that group, and realizes the needed conjugation.
-/

namespace Doro.Imported

open TauCeti CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
open CFSG.LieType.AlgebraicGroups CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley
open scoped commutatorElement

theorem e6_odd_diag_fusion {K : Type} [Field K] [Finite K] (hK : Odd (Nat.card K))
    (a : Fin Tag.E6.rank → Kˣ) (t : adjointGroup Tag.E6 K) (ht : orderOf t = 2) :
    IsConj (rootDiagAut Tag.E6 K a t) t := by
  classical
  let _ : Fintype K := Fintype.ofFinite K
  let L := AlgebraicClosure K
  let ι := algebraMap K L
  let p := ringChar K
  let _ : CharP K p := ringChar.charP K
  obtain ⟨n, hp, hcard⟩ := FiniteField.card K p
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  let Fr := iterateFrobenius L p n
  have hFr : ∀ c, Fr c = c ^ Nat.card K := fun c => by
    rw [show Fr = iterateFrobenius L p n from rfl, iterateFrobenius_def, Nat.card_eq_fintype_card,
      hcard]
  let f : ModGL Tag.E6 K →* ModGL Tag.E6 L := baseChangeGL ι
  let x := f (t : ModGL Tag.E6 K)
  let b : Fin Tag.E6.rank → Lˣ := fun i => Units.map ι.toMonoidHom (a i)
  let d := rootDiagUnit Tag.E6 b
  let R := adjointGroup Tag.E6 L ⊓ (Units.map (entrywiseHom Fr)).eqLocus (MonoidHom.id _)
  obtain ⟨-, hR, -, hD⟩ := exceptional_Lang_Frobenius_fixed_derived_root_group Tag.E6 K hK L Fr hFr
  have hxR : x ∈ R := hR ⟨t, t.2, rfl⟩
  have ht2 : (t : ModGL Tag.E6 K) ^ 2 = 1 := by
    rw [← Subgroup.coe_pow, ← ht, pow_orderOf_eq_one, Subgroup.coe_one]
  have hx2 : x ^ 2 = 1 := by rw [show x = f t.val from rfl, ← map_pow, ht2, map_one]
  obtain ⟨h, hh, u, -, hu, -⟩ :=
    G2_F4_E6_E8_rational_inner_diagonal_involution_fixed_p_components
      Tag.E6 K L (.inr (.inr (.inl rfl))) hK Fr hFr hxR hx2
  have hd : d ∈ R := by
    refine ⟨(exceptional_Lang_adjoint_diagonal_lift _ _ b).1, ?_⟩
    change Units.map (entrywiseHom Fr) (rootDiagUnit Tag.E6 b) = rootDiagUnit Tag.E6 b
    apply Units.ext
    change entrywise Fr (rootDiag b) = rootDiag b
    rw [entrywise_rootDiag]
    congr 1
    funext i
    apply Units.ext
    change Fr (ι (a i)) = ι (a i)
    rw [hFr, ← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card]
  have hc : Commute d (h*x*h⁻¹) := by
    rw [hu, commute_iff_eq]
    change rootDiagUnit Tag.E6 b * _ = _ * rootDiagUnit Tag.E6 b
    rw [← rootDiagUnit_mul, ← rootDiagUnit_mul, mul_comm b]
  have hcomm : ⁅d,h⁻¹⁆ ∈ ⁅R,R⁆ := Subgroup.commutator_mem_commutator hd (R.inv_mem hh)
  rw [show ⁅R,R⁆ = (adjointGroup Tag.E6 K).map f from hD] at hcomm
  obtain ⟨g,hg,hfg⟩ := hcomm
  refine (isConj_iff.mpr ⟨⟨g,hg⟩, ?_⟩).symm
  apply Subtype.ext
  apply (show Function.Injective f from baseChangeGL_injective ι)
  change f (g * (t : ModGL Tag.E6 K) * g⁻¹) =
    f (rootDiagUnit Tag.E6 a * t * (rootDiagUnit Tag.E6 a)⁻¹)
  simp only [map_mul, map_inv,
    show f (rootDiagUnit Tag.E6 a) = d from baseChangeGL_rootDiagUnit ι a, hfg]
  exact conj_via_commuting_conjugate hc

theorem e6_odd (q : PrimePower) (hv : (LieTypeIndex.E6 q).Valid) (hp : q.p ≠ 2) :
    Entry (ValidLieTypeIndex.Group ⟨.E6 q,hv⟩) := by
  obtain ⟨K,_,_,hK,⟨e⟩⟩ := adjointModelOdd Tag.E6 LieTypeIndex.E6
    CFSG.TauCetiBridge.untwistedBridge_E6 q hv hp
  obtain ⟨Φ,-,hker,-⟩ := exists_outer_hom_E (K := K) (τ := .E6) (Or.inl rfl)
  have hodd : Odd (Nat.card K) := by
    rw [hK, q.card_def]
    exact (q.prime_p.odd_of_ne_two hp).pow
  exact entry_of_diag_stable e Φ (fun _ _ =>
    Prod.ext (CFSG.RankThree.PartOne.OutStructure.ringAut_comm K _ _) (mul_comm _ _))
    (rootDiagAutHom Tag.E6 K) hker (e6_odd_diag_fusion hodd)

end Doro.Imported
