import DoroIntegration.E6Fusion
import DoroIntegration.OuterCriterion
import DoroIntegration.AdjointModel
import CFSG.LieType.Chevalley.OrdinaryEOuterOrder
import CFSG.LocalAnalysis.SeitzReduction.HypothesisOneClassCascade
import CFSG.LocalAnalysis.SeitzReduction.HypothesisOneClassD4Torus
import DoroBridge.EvenBridgeE6E7

/-! # Diagonal fusion in even E₆

AxiomMath's cascade reduction gives an orthogonal family of root elements.
A diagonal changes their nonzero parameters. In characteristic two the
torus of the simple group can set every parameter to one, before and after
the diagonal is applied.
-/

namespace Doro.Imported

open TauCeti CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
open CFSG.SeitzReduction CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley

theorem isConj_of_same_normal_form {G : Type} [Group G] {H : Subgroup G}
    (a : MulAut H) (t g : H) {h k : G} (hh : h ∈ H) (hk : k ∈ H)
    (he : h * (↑(g * t * g⁻¹) : G) * h⁻¹ = k * (↑(a (g * t * g⁻¹)) : G) * k⁻¹) :
    IsConj (a t) t := by
  let H₁ : H := ⟨h,hh⟩
  let H₂ : H := ⟨k,hk⟩
  have eq : H₁ * (g * t * g⁻¹) * H₁⁻¹ = H₂ * a (g * t * g⁻¹) * H₂⁻¹ :=
    Subtype.ext he
  rw [map_mul,map_mul,map_inv] at eq
  refine isConj_iff.mpr ⟨g⁻¹ * H₁⁻¹ * H₂ * a g, ?_⟩
  calc
    _ = g⁻¹ * H₁⁻¹ * (H₂ * (a g * a t * (a g)⁻¹) * H₂⁻¹) * H₁ * g := by group
    _ = t := by rw [← eq]; group

theorem e6_even_diag_fusion {K : Type} [Field K] [Finite K] [CharP K 2]
    (a : Fin Tag.E6.rank → Kˣ) (t : adjointGroup Tag.E6 K) (ht : orderOf t = 2) :
    IsConj (rootDiagAut Tag.E6 K a t) t := by
  have ht2 : t ^ 2 = 1 := ht ▸ pow_orderOf_eq_one t
  obtain ⟨g,F,-,hF,horth,c,hc,he⟩ :=
    exists_conj_eq_cascade_prod_of_pairwise (.inr (.inl rfl)) ht2
  have hr : ∀ γ ∈ F, IsRoot Tag.E6 γ := fun γ hγ => (hF γ hγ).2.1
  let c' := fun γ => (rootChar a γ : K) * c γ
  have hc' : ∀ γ ∈ F, c' γ ≠ 0 := fun γ hγ => mul_ne_zero (Units.ne_zero _) (hc γ hγ)
  obtain ⟨h,hh,-,-,heh⟩ :=
    exists_torus_conj_frame_prod (fun i => .inl (by simp [Tag.symmetrizer])) hr horth c hc
  obtain ⟨k,hk,-,-,hek⟩ :=
    exists_torus_conj_frame_prod (fun i => .inl (by simp [Tag.symmetrizer])) hr horth c' hc'
  apply isConj_of_same_normal_form _ _ g hh hk
  rw [coe_rootDiagAut,he,heh]
  apply Eq.trans hek.symm
  congr 2
  let d := rootDiagUnit Tag.E6 a
  have hm := map_list_prod (MulAut.conj d) (F.map fun γ => pinnedX Tag.E6 K γ (c γ))
  simp only [MulAut.conj_apply, List.map_map] at hm
  rw [show rootDiagUnit Tag.E6 a = d from rfl, hm]
  exact congrArg List.prod (List.map_congr_left fun γ hγ =>
    (rootDiagUnit_conj_pinnedX a (hr γ hγ) (c γ)).symm)

theorem e6_even (q : PrimePower) (hv : (LieTypeIndex.E6 q).Valid) (hp : q.p = 2) :
    Entry (ValidLieTypeIndex.Group ⟨.E6 q,hv⟩) := by
  obtain ⟨K,_,_,hK,⟨e⟩⟩ := adjointModel Tag.E6 LieTypeIndex.E6
    CFSG.TauCetiBridge.untwistedBridge_E6 CFSG.TauCetiBridge.DoroEven.untwistedBridgeEven_E6 q hv
  obtain ⟨Φ,-,hker,-⟩ := exists_outer_hom_E (K := K) (τ := .E6) (Or.inl rfl)
  let _ : CharP K 2 := CFSG.LocalAnalysis.ComponentInitial.finite_field_prime_power_characteristic
    Nat.prime_two q.exponent_pos (by rw [hK, q.card_def, hp])
  exact entry_of_diag_stable e Φ (ringAut_prod_comm K _) (rootDiagAutHom Tag.E6 K) hker
    e6_even_diag_fusion

end Doro.Imported
