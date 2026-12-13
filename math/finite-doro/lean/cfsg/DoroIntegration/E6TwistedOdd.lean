import DoroIntegration.E6Twisted
import CFSG.LieType.Chevalley.CLSOddE7RationalDerivedIndex
import CFSG.LieType.AlgebraicGroups.RationalInnerInvolution
import CFSG.LieType.AlgebraicGroups.ConnectedToralLang
import CFSG.LieType.Chevalley.LangAdjointDiagonalLift
import CFSG.LieType.Chevalley.OddDiagramFrobeniusFixedDerived
import CFSG.LieType.Chevalley.DiagramCoordinateFixedStructure

/-! # Diagonal fusion for odd ²E₆

The algebraic group has a diagram-stable toral representative of every
rational involution. The toral centralizer is connected, so Lang's theorem
for the diagram Frobenius makes the conjugator rational. Its commutator
with a compatible diagonal realizes that diagonal's action in the finite
root group.
-/

namespace Doro.Imported

open TauCeti CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
open CFSG.LieType.AlgebraicGroups CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley CFSG.LieType.Chevalley.ToralSign
open scoped commutatorElement

private theorem twistedE6_rational_torus
    {p f : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hf : 1 ≤ f)
    {L : Type} [Field L] [IsAlgClosed L] [CharP L p]
    {x : ModGL TwistTag.E6.tag L}
    (hx : x ∈ twistedFixedGroup TwistTag.E6 L (iterateFrobenius L p f)) (hx2 : x ^ 2 = 1) :
    ∃ h ∈ twistedFixedGroup TwistTag.E6 L (iterateFrobenius L p f),
      ∃ a, h*x*h⁻¹ = rootDiagUnit TwistTag.E6.tag a := by
  let τ := TwistTag.E6.tag
  let F := frobTwistGL τ L p f (diagramMap TwistTag.E6 L)
  have hFG : ∀ g ∈ adjointGroup τ L, F g ∈ adjointGroup τ L := fun _ hg =>
    twistHom_mem_adjointGroup TwistTag.E6 L (iterateFrobenius L p f) hg
  have hxF : F x = x := hx.2
  obtain ⟨g,hg,m,-,hgx,hFt⟩ :=
    (rational_inner_involution_diagram_stable_toral_representative L p hp2 f).2.1 x hx.1 hxF hx2
  let a := signMaskTuple τ L m
  have ha : ∀ i, a i = 1 ∨ a i = -1 := by
    dsimp only [a]
    rw [← signCharTuple_signMaskChar]
    exact signCharTuple_sign _
  change g * x * g⁻¹ = rootDiagUnit τ a at hgx
  change F (rootDiagUnit τ a) = rootDiagUnit τ a at hFt
  have hFgx : F g * x * (F g)⁻¹ = rootDiagUnit τ a := by
    rw [← hFt, ← hgx, map_mul, map_mul, map_inv, hxF]
  have hc : g * (F g)⁻¹ ∈ toralCentralizer τ L a := by
    refine mem_toralCentralizer.2 ⟨mul_mem hg (inv_mem (hFG g hg)), ?_⟩
    calc
      _ = (g * x * g⁻¹) * (g * (F g)⁻¹) * (rootDiagUnit τ a)⁻¹ := by rw [hgx]
      _ = g * (F g)⁻¹ * (F g * x * (F g)⁻¹) * (rootDiagUnit τ a)⁻¹ := by group
      _ = g * (F g)⁻¹ := by rw [hFgx]; group
  have hZ := (connected_exceptional_toral_centralizer_Lang p hp2 L τ
    (.inr (.inr (.inl rfl))) a ha).1.1
  have hFZ : ∀ y ∈ toralCentralizer τ L a, F y ∈ toralCentralizer τ L a := by
    intro y hy
    obtain ⟨hy,hc'⟩ := mem_toralCentralizer.1 hy
    refine mem_toralCentralizer.2 ⟨hFG y hy, ?_⟩
    simpa only [map_mul, map_inv, hFt] using congrArg F hc'
  obtain ⟨-, -, -, hlang⟩ := exists_frobTwist_restriction p
    (Z := toralCentralizer τ L a) hZ hf (diagramMap TwistTag.E6 L) hFZ
  obtain ⟨z,hz,heq⟩ := hlang _ hc
  obtain ⟨hzG,hzc⟩ := mem_toralCentralizer.1 hz
  refine ⟨z*g, ⟨mul_mem hzG hg, ?_⟩, a, ?_⟩
  · change F (z*g) = z*g
    change z⁻¹ * F z = g * (F g)⁻¹ at heq
    rw [map_mul, inv_mul_eq_iff_eq_mul.mp heq]
    group
  · have he : rootDiagUnit τ a * z = z * rootDiagUnit τ a :=
      mul_inv_eq_iff_eq_mul.mp hzc
    calc
      _ = z * (g*x*g⁻¹) * z⁻¹ := by group
      _ = rootDiagUnit τ a := by rw [hgx, ← he]; group

theorem twistedE6_odd_diag_fusion
    {p f : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hf : 1 ≤ f)
    {K : Type} [Field K] [Finite K] (hK : Nat.card K = (p ^ f) ^ 2)
    (σ : K ≃+* K) (hσ : ∀ c, σ c = c ^ (p ^ f))
    (u : (a : Fin TwistTag.E6.foldedTag.rank) → (orbitField TwistTag.E6 K σ.toRingHom a)ˣ)
    (t : twistedE6RootGroup K σ) (ht : orderOf t = 2) :
    IsConj (compatDiagAutHom TwistTag.E6 K σ.toRingHom u t) t := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let L := AlgebraicClosure K
  let ι := algebraMap K L
  have hK2 : Nat.card K = p ^ (2*f) := by rw [hK, ← pow_mul, mul_comm]
  let _ : CharP K p := finite_field_prime_power_characteristic hp (by omega) hK2
  let _ : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  let Fr := iterateFrobenius L p f
  have hFr : ∀ c, Fr c = c ^ (p ^ f) := fun c => by
    rw [show Fr = iterateFrobenius L p f from rfl, iterateFrobenius_def]
  have hodd : Odd (p ^ f) := (hp.odd_of_ne_two hp2).pow
  obtain ⟨-, -, hR, -, -, -, hD⟩ := odd_diagram_Frobenius_fixed_derived_root_group TwistTag.E6
    hp hf hodd K hK σ.toRingHom hσ L Fr hFr
  let R := twistedFixedGroup TwistTag.E6 L Fr
  let F : ModGL TwistTag.E6.tag K →* ModGL TwistTag.E6.tag L := baseChangeGL ι
  let x := F (t : ModGL TwistTag.E6.tag K)
  have hx : x ∈ R := hR ⟨t,t.2,rfl⟩
  have hx2 : x ^ 2 = 1 := by
    rw [show x = F t.val from rfl, ← map_pow, ← Subgroup.coe_pow, ← ht, pow_orderOf_eq_one,
      Subgroup.coe_one, map_one]
  obtain ⟨h,hh,v,hu⟩ := twistedE6_rational_torus hp2 hf hx hx2
  let a := compatDiag TwistTag.E6 σ.toRingHom u
  let b := fun i => Units.map ι.toMonoidHom (a i)
  let d := rootDiagUnit TwistTag.E6.tag b
  have hdb : F (rootDiagUnit TwistTag.E6.tag a) = d := baseChangeGL_rootDiagUnit ι a
  have hd : d ∈ R := by
    refine ⟨(exceptional_Lang_adjoint_diagonal_lift _ _ b).1, ?_⟩
    change twistHom TwistTag.E6 L Fr d = d
    have eq : ι.comp σ.toRingHom = Fr.comp ι := RingHom.ext fun w => by
      change ι (σ w) = Fr (ι w)
      rw [hσ,hFr,map_pow]
    rw [← hdb]
    exact (twistHom_baseChangeGL (t := .E6) ι eq _).trans
      (congrArg F (twistHom_rootDiagUnit (compatDiag_perm u)))
  have hc : Commute d (h*x*h⁻¹) := by
    rw [hu, commute_iff_eq]
    change rootDiagUnit TwistTag.E6.tag b * _ = _ * rootDiagUnit TwistTag.E6.tag b
    rw [← rootDiagUnit_mul, ← rootDiagUnit_mul, mul_comm b]
  have hcomm : ⁅d,h⁻¹⁆ ∈ ⁅R,R⁆ := Subgroup.commutator_mem_commutator hd (R.inv_mem hh)
  rw [show ⁅R,R⁆ = (twistedE6RootGroup K σ).map F from hD] at hcomm
  obtain ⟨g,hg,hfg⟩ := hcomm
  refine (isConj_iff.mpr ⟨⟨g,hg⟩, ?_⟩).symm
  apply Subtype.ext
  apply (show Function.Injective F from baseChangeGL_injective ι)
  rw [coe_compatDiagAutHom]
  change F (g * t.val * g⁻¹) =
    F (rootDiagUnit TwistTag.E6.tag a * t.val * (rootDiagUnit TwistTag.E6.tag a)⁻¹)
  simp only [map_mul, map_inv, hdb, hfg]
  exact conj_via_commuting_conjugate hc

theorem twistedE6_odd (q : PrimePower) (hv : (LieTypeIndex.twistedE6 q).Valid)
    (hp : q.p ≠ 2) : Entry (ValidLieTypeIndex.Group ⟨.twistedE6 q,hv⟩) := by
  obtain ⟨K,_,_,σ,hK,hσ,⟨e⟩,Φ,hker⟩ := twistedE6_model q hv
    (CFSG.TauCetiBridge.Twisted.twistedBridge_twistedE6 q hv hp)
  exact entry_of_diag_stable e Φ (CFSG.RankThree.PartOne.OutStructure.ringAut_comm K)
    (compatDiagAutHom TwistTag.E6 K σ.toRingHom) hker
    (twistedE6_odd_diag_fusion q.prime_p hp q.exponent_pos hK σ hσ)

end Doro.Imported
