import DoroIntegration.E6Even
import DoroIntegration.E6Twisted
import DoroBridge.EvenBridgeTwistedE6
import DoroBridge.TwistedE6.Kill

/-! # Diagonal fusion in even ²E₆

The finite root group has a reduction to orthogonal root orbits. A compatible
diagonal scales coefficients by the corresponding root character. The two
coefficients in an orbit remain conjugate under the field involution.
Normalizing each frame by the relative torus therefore gives the same product.
-/

namespace Doro.Imported

open TauCeti CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
open CFSG.SeitzReduction CFSG.SeitzReduction.DoroEven CFSG.LieType.Steinberg.Adjoint
open CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley

private theorem twistedE6_scale_compatible {K : Type} [Field K] (σ : K →+* K)
    (u : (a : Fin TwistTag.E6.foldedTag.rank) → (orbitField TwistTag.E6 K σ a)ˣ)
    (γ : Fin TwistTag.E6.tag.rank → ℤ) :
    (rootChar (compatDiag TwistTag.E6 σ u) (permLattice TwistTag.E6.perm γ) : K) =
      σ (rootChar (compatDiag TwistTag.E6 σ u) γ) := by
  have h : rootChar (compatDiag TwistTag.E6 σ u) (permLattice TwistTag.E6.perm γ) =
      Units.map σ.toMonoidHom (rootChar (compatDiag TwistTag.E6 σ u) γ) := by
    rw [rootChar_permLattice]
    simp only [rootChar, compatDiag_perm, map_prod, map_zpow]
  exact congrArg Units.val h

private theorem twistedE6_diag_conj_relX {K : Type} [Field K] (σ : K →+* K)
    (u : (a : Fin TwistTag.E6.foldedTag.rank) → (orbitField TwistTag.E6 K σ a)ˣ)
    {γ : Fin TwistTag.E6.tag.rank → ℤ} (hγ : IsRoot TwistTag.E6.tag γ) (c : K) :
    let b := compatDiag TwistTag.E6 σ u
    rootDiagUnit TwistTag.E6.tag b * twistedE6RelX K σ γ c * (rootDiagUnit TwistTag.E6.tag b)⁻¹ =
      twistedE6RelX K σ γ ((rootChar b γ : K) * c) := by
  intro b
  unfold twistedE6RelX
  split
  · exact rootDiagUnit_conj_pinnedX b hγ c
  · unfold twistedE6PairX
    rw [mul_mul_mul_commute_conj, rootDiagUnit_conj_pinnedX b hγ,
        rootDiagUnit_conj_pinnedX b (hγ.permLattice TwistTag.E6.cartan_perm), map_mul,
        twistedE6_scale_compatible σ u γ]
  where
    mul_mul_mul_commute_conj {G : Type} [Group G] (d x y : G) :
        d * (x*y) * d⁻¹ = (d*x*d⁻¹) * (d*y*d⁻¹) := by group

theorem twistedE6_even_diag_fusion {f : ℕ} (hf : 1 ≤ f)
    {K : Type} [Field K] [Finite K] (hK : Nat.card K = (2 ^ f) ^ 2)
    (σ : K ≃+* K) (hσ : ∀ c, σ c = c ^ (2 ^ f))
    (u : (a : Fin TwistTag.E6.foldedTag.rank) → (orbitField TwistTag.E6 K σ.toRingHom a)ˣ)
    (t : twistedE6RootGroup K σ) (ht : orderOf t = 2) :
    IsConj (compatDiagAutHom TwistTag.E6 K σ.toRingHom u t) t := by
  let _ : CharP K 2 := CFSG.LocalAnalysis.ComponentInitial.finite_field_prime_power_characteristic
    Nat.prime_two (by omega : 1 ≤ 2 * f) (by rw [hK, ← pow_mul, mul_comm])
  have hσσ : ∀ x : K, σ (σ x) = x := fun x => by
    have h := congrArg (fun g : K ≃+* K => g x) (twistedE6_sigma_pow_order hK hσ)
    simpa [TwistTag.order, pow_two] using h
  have ht2 : t ^ 2 = 1 := ht ▸ pow_orderOf_eq_one t
  obtain ⟨a,ha⟩ := exists_conj_mem_graphFixedPosUnipotent_of_sq_eq_one σ ht2
  have hx : (↑(a * t * a⁻¹) : ModGL TwistTag.E6.tag K) ^ 2 = 1 := by
    rw [← Subgroup.coe_pow, conj_pow, ht2, mul_one, mul_inv_cancel, Subgroup.coe_one]
  obtain ⟨g,hg,R,-,hpos,horth,c,hc,he⟩ := twistedE6FrameReduction hf hK hσ _ ha hx
  let w : twistedE6RootGroup K σ := ⟨g,hg⟩ * a
  have hw : (↑(w * t * w⁻¹) : ModGL TwistTag.E6.tag K) =
      (R.map fun γ => twistedE6RelX K σ.toRingHom γ (c γ)).prod := by
    rw [← he]
    simp only [w, Subgroup.coe_mul, Subgroup.coe_inv]
    group
  have hr : ∀ γ ∈ R, IsRoot TwistTag.E6.tag γ := by
    intro γ hγ
    apply (hpos γ _).1
    exact List.mem_flatMap.mpr ⟨γ,hγ, by unfold twistedE6Unit; split <;> simp⟩
  have hp : ∀ γ ∈ R, permLattice TwistTag.E6.perm γ ≠ γ →
      iform γ (permLattice TwistTag.E6.perm γ) = 0 := by
    intro γ hγ hn
    have h := (List.pairwise_flatMap.mp horth).1 γ hγ
    simpa [twistedE6Unit, hn] using h
  let b := compatDiag TwistTag.E6 σ.toRingHom u
  let c' := fun γ => (rootChar b γ : K) * c γ
  have hc' : ∀ γ ∈ R, c' γ ≠ 0 ∧
      (permLattice TwistTag.E6.perm γ = γ → σ.toRingHom (c' γ) = c' γ) := by
    intro γ hγ
    refine ⟨mul_ne_zero (Units.ne_zero _) (hc γ hγ).1, fun h => ?_⟩
    dsimp only [c',b]
    rw [map_mul, (hc γ hγ).2 h, ← twistedE6_scale_compatible σ.toRingHom u γ, h]
  obtain ⟨h,hh,heh⟩ := exists_twistedE6_torus_conj_relX_prod (σ := σ.toRingHom)
    hσσ hr hp (List.pairwise_flatMap.mp horth).2 c hc
  obtain ⟨k,hk,hek⟩ := exists_twistedE6_torus_conj_relX_prod (σ := σ.toRingHom)
    hσσ hr hp (List.pairwise_flatMap.mp horth).2 c' hc'
  apply isConj_of_same_normal_form _ _ w hh hk
  rw [coe_compatDiagAutHom, hw, heh]
  apply Eq.trans hek.symm
  congr 2
  rw [conj_list_prod_map]
  exact congrArg List.prod (List.map_congr_left fun γ hγ =>
    (twistedE6_diag_conj_relX σ.toRingHom u (hr γ hγ) (c γ)).symm)

theorem twistedE6_even (q : PrimePower) (hv : (LieTypeIndex.twistedE6 q).Valid)
    (hp : q.p = 2) : Entry (ValidLieTypeIndex.Group ⟨.twistedE6 q,hv⟩) := by
  obtain ⟨K,_,_,σ,hK,hσ,⟨e⟩,Φ,hker⟩ := twistedE6_model q hv
    (CFSG.TauCetiBridge.DoroEven.twistedBridgeEven_twistedE6 q hv hp)
  rw [q.card_def, hp] at hK hσ
  exact entry_of_diag_stable e Φ (CFSG.RankThree.PartOne.OutStructure.ringAut_comm K)
    (compatDiagAutHom TwistTag.E6 K σ.toRingHom) hker
    (twistedE6_even_diag_fusion q.exponent_pos hK σ hσ)

end Doro.Imported
