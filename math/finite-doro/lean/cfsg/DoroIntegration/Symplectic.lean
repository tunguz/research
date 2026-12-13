import TauCeti.GroupTheory.SpecificGroups.CFSG.BasicProperties.TypeC
import CFSG.ClassicalGroups.Symplectic.Model
import CFSG.RankThree.PartOne.S11d.OutAbstract
import CFSG.LocalAnalysis.ComponentInitial.SymplecticPerfectCoverOuterPrime

/-!
# Symplectic groups in the TauCeti catalogue

AxiomMath's semilinear generation and cyclic quotient results put every
commutator of automorphisms in the linear group. Linear automorphisms have
inner squares. This gives the condition `OutPNice` at three in every
characteristic. The matrix comparison below identifies the quotient by
scalars in AxiomMath's model with TauCeti's quotient by the center.
-/

namespace Doro.Imported

open TauCeti CFSG.Assembly.LowTwoRank CFSG.ClassicalGroups.Symplectic
open CFSG.RankThree.PartOne.OutStructure
open CFSG.LocalAnalysis.ComponentInitial.SymplecticHigher

noncomputable def symplecticEquiv (r : ℕ) (K : Type) [Field K] :
    GLSymplecticFin r K ⧸ Subgroup.center (GLSymplecticFin r K) ≃*
      StatedProj (StatedSp r K) := by
  rw [statedSp_eq_GLSymplectic]
  let e := GLSymplecticFin.mulEquivGLSymplectic r K
  exact QuotientGroup.congr _ _ e ((Subgroup.map_center_eq e).trans center_GLSymplectic_eq)

private theorem odd_power_of_inner_square {G : Type} [Group G]
    {δ : MulAut G} (hs : δ ^ 2 ∈ Inn G) (k : ℕ) (hk : δ ^ (3 ^ k) ∈ Inn G) :
    δ ∈ Inn G := by
  obtain ⟨m, hm⟩ := (show Odd (3 : ℕ) from ⟨1, rfl⟩).pow (n := k)
  rw [hm, pow_succ, pow_mul] at hk
  exact ((Inn G).mul_mem_cancel_left ((Inn G).pow_mem hs m)).mp hk

theorem symplectic_outPNice_of_semilinear (K : Type) [Field K] [Finite K]
    {r : ℕ} (hr : 1 ≤ r) (top : spSemilinearAutGroup r K = ⊤) :
    OutPNice 3 (StatedProj (StatedSp r K)) := by
  let _ : NeZero r := ⟨by omega⟩
  let _ : Fintype K := Fintype.ofFinite K
  obtain ⟨hID, _, hn, _, ⟨g, _, hg⟩, _⟩ :=
    standard_outer_quotient (K := K) hr
  let _ : (spLinearAutGroup r K).Normal := by
    refine ⟨fun d hd a => ?_⟩
    have ha : a ∈ spSemilinearAutGroup r K := by rw [top]; exact Subgroup.mem_top _
    have hd' : d ∈ spSemilinearAutGroup r K := by rw [top]; exact Subgroup.mem_top _
    exact Subgroup.mem_subgroupOf.mp
      (hn.conj_mem ⟨d, hd'⟩ (Subgroup.mem_subgroupOf.mpr hd) ⟨a, ha⟩)
  have cyclic (a : MulAut (StatedProj (StatedSp r K))) :
      ∃ k : ℤ, g ^ k * a ∈ spLinearAutGroup r K :=
    hg a (top ▸ Subgroup.mem_top a)
  exact outPNice_of_tower (by decide) g (E := ⊤) hID
    (fun _ hd => odd_power_of_inner_square (sq_mem_inner_of_mem_spLinearAutGroup hd))
    (fun _ _ => trivial) (fun a b _ => commutator_mem_of_cyclic_quotient g cyclic a b)
    (fun a _ => cyclic a)

theorem symplectic_outPNice (K : Type) [Field K] [Finite K] {r : ℕ} (hr : 3 ≤ r) :
    OutPNice 3 (StatedProj (StatedSp r K)) :=
  symplectic_outPNice_of_semilinear K (by omega) (automorphism_generation (K := K) hr).1

private theorem symplectic_index (d : TypeCLieIndex) : OutPNice 3 d.Group := by
  let e := d.projectiveSymplecticEquivGroup.symm.trans (symplecticEquiv _ _)
  exact OutPNice.of_mulEquiv e (symplectic_outPNice _ (by simpa using d.three_le_rank))

/-- All valid split type-C entries satisfy AxiomMath's outer-group criterion at three. -/
theorem symplectic_typeC (r : ℕ) (q : PrimePower) (hv : (LieTypeIndex.C r q).Valid) :
    OutPNice 3 (ValidLieTypeIndex.Group ⟨.C r q,hv⟩) := by
  unfold ValidLieTypeIndex.Group
  rw [ValidLieTypeIndex.steinberg_C, GraphTwistedIndex.steinberg_C]
  exact symplectic_index ⟨⟨_, hv⟩, trivial⟩

end Doro.Imported
