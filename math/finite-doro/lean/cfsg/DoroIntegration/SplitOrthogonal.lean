import DoroIntegration.Screen
import CFSG.LocalAnalysis.ComponentInitial.OrthogonalModelOuterTwoPart
import CFSG.RankThree.PartTwo.Census.Carrier.SpinDOdd

/-!
# Automorphisms of even-dimensional orthogonal groups

In the range where all automorphisms are semilinear similarities, their
commutators come from linear similarities. Squaring makes the multiplier a
square, so scalar correction gives an isometry inducing the same action.
The orthogonal group's abelianization has exponent dividing two. A second
squaring therefore gives an inner automorphism. The fourth power of an
element of order dividing three is the element itself.
-/

namespace Doro.Imported

open TauCeti CFSG.Assembly.LowTwoRank CFSG.ClassicalGroups.Orthogonal CFSG.LieType.Universal.Spin
open CFSG.ComponentClassification.CatalogueBOrthogonalSemilinear
open CFSG.ComponentClassification.CatalogueBOrthogonalSemilinearFiltration
open CFSG.ComponentClassification.CatalogueBOrthogonalPointData
open CFSG.ComponentClassification.CatalogueBOrthogonalPointPlusFamilyOrbit
open CFSG.ComponentClassification.OuterAutomorphisms
open CFSG.LocalAnalysis.ComponentInitial CFSG.LocalAnalysis.ComponentInitial.OrthogonalOuter
open scoped commutatorElement

private theorem entry_of_fourth_inner {T G : Type} [Group T] [Group G] (e : T ≃* G)
    (h : ∀ a b : MulAut G, ⁅a,b⁆ ^ 4 ∈ inner G) : Entry T := by
  right
  intro r s hr he t _
  have hc := h (MulAut.congr e s) (MulAut.congr e r)
  have r4 : r ^ 4 = r := by rw [pow_succ, pow_succ, pow_two, hr, one_mul]
  rw [← map_commutatorElement, he, ← map_pow, r4] at hc
  obtain ⟨g,hg⟩ := hc
  have hin : MulAut.conj (e.symm g) = r := by
    apply (MulAut.congr e).injective
    rw [congr_conj, e.apply_symm_apply, hg]
  rw [← hin]
  exact (isConj_iff.mpr ⟨_, rfl⟩).symm

private theorem orthogonal_fourth_inner {K : Type} [Field K] [Finite K]
    {ι : Type} [Fintype ι] [DecidableEq ι] {d p : ℕ}
    (e : ι ≃ Fin d) (Q₀ : QuadraticForm K (ι → K)) (hab : IsometryAbelianizationBound p Q₀)
    {Q : QuadraticForm K (Fin d → K)} (he : Q = reindexQuadraticForm e Q₀)
    (hne : Q ≠ 0) (htop : matrixProjectiveImage Q = ⊤) (a b : MulAut (matrixProjectiveDerived Q)) :
    ⁅a,b⁆ ^ 4 ∈ inner (matrixProjectiveDerived Q) := by
  have hQ : ∃ v, Q v ≠ 0 := DFunLike.ne_iff.mp hne
  have hl : ⁅a,b⁆ ∈ (linearConjugationHom Q).range := by
    have all (x) : x ∈ matrixProjectiveImage Q := htop ▸ Subgroup.mem_top x
    obtain ⟨x,rfl⟩ := all a
    obtain ⟨y,rfl⟩ := all b
    have hc : ⁅x,y⁆ ∈ linearSimilarityPairs Q := similarity_commutator_le_linear Q
      (Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y))
    exact ⟨⟨_,hc⟩, map_commutatorElement (matrixProjectiveConjugationHom Q) x y⟩
  have hiso : ⁅a,b⁆ ^ 2 ∈ (isometryConjugationHom Q).range := by
    obtain ⟨g,hg⟩ := hl
    rw [← hg, ← map_pow]
    exact linearConjugationHom_mem_range_of_multiplier_eq_sq Q hQ _ _
      (map_pow (multiplierHom Q hQ) g 2)
  obtain ⟨A,hA⟩ := hiso
  rw [inner_eq_map_commutator]
  refine ⟨A ^ 2, ?_, by rw [map_pow, hA, ← pow_mul]⟩
  rw [← Group.Abelianization.ker_of]
  change Group.Abelianization.of (A ^ 2) = 1
  rw [map_pow]
  subst Q
  let φ := MulEquiv.abelianizationCongr (matrixIsometriesReindexEquiv e Q₀)
  apply φ.injective
  rw [map_pow, map_one]
  let _ := hab.1
  exact Monoid.exponent_dvd_iff_forall_pow_eq_one.mp
    (CFSG.IsElementaryAbelian.exponent_dvd_p 2 _) _

theorem orthogonal_plus_entry {T : Type} [Group T] {n p f : ℕ}
    (model : StatedClassicalModel T .POmegaPlus n p f) (hn : 5 ≤ n) : Entry T := by
  obtain ⟨_, K, _, _, hK, ⟨e⟩⟩ := id model
  have hab := orthogonal_model_isometry_abelianization_order_bound T .POmegaPlus
    (.inr (.inl rfl)) n p f model K hK (quadPlus n K) (coe_quadPlus n K) e
  have htop : matrixProjectiveImage (coordinateQuadPlus n K) = ⊤ := by
    rw [← ((orthogonal_geometry_model_stabilizer_preserving_image T .POmegaPlus
      (.inr (.inl rfl)) n p f model) K hK e).1]
    exact (orthogonal_geometry_plus_point_family_orbit model hK e).2.2.2.2.1 hn
  exact entry_of_fourth_inner (coordinatePlusWitnessEquiv K e)
    (orthogonal_fourth_inner (plusIndexEquiv n) (quadPlus n K) hab rfl
      (coordinate_model_intrinsic_plus model K hK e).1 htop)

theorem orthogonal_minus_entry {T : Type} [Group T] {n p f : ℕ}
    (model : StatedClassicalModel T .POmegaMinus n p f) : Entry T := by
  obtain ⟨⟨_, _, hn⟩, K, _, _, hK, b, c, hirr, ⟨e⟩⟩ := id model
  have hn1 : 1 ≤ n := by omega
  have hab := orthogonal_model_isometry_abelianization_order_bound T .POmegaMinus
    (.inr (.inr rfl)) n p f model K hK b c hirr (quadMinus n K b c) (coe_quadMinus n K b c) e
  have htop : matrixProjectiveImage (coordinateQuadMinus n K hn1 b c) = ⊤ := by
    rw [← ((orthogonal_geometry_model_stabilizer_preserving_image T .POmegaMinus
      (.inr (.inr rfl)) n p f model) hn1 K hK b c hirr e).1]
    exact ((OrthogonalTail.orthogonal_geometry_tail_model_point_family_invariant T
      .POmegaMinus (.inr rfl) n p f model) hn1 K hK b c hirr).2
  exact entry_of_fourth_inner (coordinateMinusWitnessEquiv K hn1 b c e)
    (orthogonal_fourth_inner (minusIndexEquiv n hn1) (quadMinus n K b c) hab rfl
      (coordinate_model_intrinsic_minus model K hK b c hirr e).1 htop)

theorem split_typeD (r : ℕ) (q : PrimePower) (hv : (LieTypeIndex.D r q).Valid)
    (hr : 5 ≤ r) : Entry (ValidLieTypeIndex.Group ⟨.D r q,hv⟩) :=
  orthogonal_plus_entry
    (CFSG.RankThree.PartTwo.Census.statedClassicalModel_typeD r q hv (MulEquiv.refl _)) hr

end Doro.Imported
