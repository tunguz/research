import DoroIntegration.LinearDet
import CFSG.LocalAnalysis.ComponentInitial.LinearHigherAutomorphismGeneration
import CFSG.LocalAnalysis.ComponentInitial.LinearHigherOuterQuotients
import TauCeti.GroupTheory.SpecificGroups.CFSG.BasicProperties.TypeA

/-!
# Involutions in the linear families

AxiomMath's automorphism generation and transport theorems show that every
commutator of automorphisms of PSL in degree at least three is induced by a
matrix. Its square preserves each involution class: an element of the
centralizer corrects the determinant of the conjugating matrix. This also
works when three divides both the degree and the order of the unit group.

We apply the result to the actual type A groups using TauCeti's comparison
with projective special linear groups.
-/

namespace Doro.Imported

open Matrix CFSG.LocalAnalysis.ComponentInitial.LinearFlag
open scoped commutatorElement

variable {n : ℕ} {F : Type} [Field F]

private theorem finite_field_commute [Finite F] (σ τ : F ≃+* F) : Commute σ τ := by
  let a := Units.mapEquiv σ.toMulEquiv
  let b := Units.mapEquiv τ.toMulEquiv
  have hab : a * b = b * a := by
    apply (IsCyclic.mulAutMulEquiv Fˣ).injective
    rw [map_mul, map_mul, mul_comm]
  change σ * τ = τ * σ
  apply RingEquiv.ext
  intro t
  by_cases ht : t = 0
  · change σ (τ t) = τ (σ t)
    simp [ht]
  · exact congrArg Units.val (DFunLike.congr_fun hab (Units.mk0 t ht))

/-- Field automorphisms and the transpose-inverse commute modulo conjugations
by invertible matrices. In particular all commutators are linear. -/
theorem linear_commutator [Finite F] (hn : 3 ≤ n) (r s : MulAut (projectiveSL n F)) :
    ⁅s, r⁆ ∈ linearAutGroup n F := by
  obtain ⟨htop, hgen⟩ := automorphism_generation (K := F) hn
  have hnrm := (standard_outer_quotients (n := n) (K := F)).2.2.1
  let : (linearAutGroup n F).Normal := by
    refine ⟨fun d hd γ => ?_⟩
    have hγ : γ ∈ standardAutGroup n F := by rw [htop]; exact Subgroup.mem_top _
    have hd' : d ∈ standardAutGroup n F := by rw [htop]; exact Subgroup.mem_top _
    exact Subgroup.mem_subgroupOf.mp
      (hnrm.conj_mem ⟨d, hd'⟩ (Subgroup.mem_subgroupOf.mpr hd) ⟨γ, hγ⟩)
  let π := QuotientGroup.mk' (linearAutGroup n F)
  have kill (A : GL (Fin n) F) : π (conjAut n F A) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (conjAut_mem_linearAutGroup A)
  have aut := standard_automorphism_transport (n := n) (K := F)
  have dual (σ : F ≃+* F) : Commute (dualAut n F) (fieldAut n F σ) := by
    calc
      dualAut n F * fieldAut n F σ =
          (dualAut n F * fieldAut n F σ * dualAut n F) * dualAut n F := by
            rw [mul_assoc (dualAut n F * _), aut.2.2.2.1, mul_one]
      _ = fieldAut n F σ * dualAut n F := by rw [aut.2.2.2.2.2.1 σ]
  have hc : Commute (π s) (π r) := by
    obtain ⟨A, σ, i, _, hs⟩ := hgen s
    obtain ⟨B, τ, j, _, hr⟩ := hgen r
    simp only [hs, hr, map_mul, map_pow, kill, one_mul]
    have ff := ((finite_field_commute σ τ).map (fieldAut n F)).map π
    exact (ff.mul_left (((dual τ).map π).pow_left i)).mul_right
      ((((dual σ).map π).symm.mul_left ((Commute.refl (π (dualAut n F))).pow_left i)).pow_right j)
  apply (QuotientGroup.eq_one_iff _).mp
  change π ⁅s, r⁆ = 1
  rw [map_commutatorElement]
  exact commutatorElement_eq_one_iff_commute.mpr hc

theorem linear_squares [Finite F] (hn : 3 ≤ n) :
    ∀ r s : MulAut (projectiveSL n F), ⁅s, r⁆ = r →
      ∀ t, orderOf t = 2 → IsConj ((r * r) t) t := by
  intro r s h t ht
  let : NeZero n := ⟨by omega⟩
  have hr := linear_commutator hn r s
  rw [h] at hr
  obtain ⟨A, hA⟩ := mem_linearAutGroup_iff.mp hr
  obtain ⟨x, rfl⟩ := proj_surjective n F t
  have hx : x * x ∈ scalars n F := by
    rw [← proj_eq_one_iff, map_mul, ← pow_two, ← ht, pow_orderOf_eq_one]
  obtain ⟨u, _, hu⟩ := mem_scalars.mp hx
  have hh : SpecialLinearGroup.toGL x * SpecialLinearGroup.toGL x =
      GeneralLinearGroup.scalar (Fin n) u := by
    apply Units.ext
    exact hu
  obtain ⟨c, hc, hdet⟩ := Doro.exists_centralizer_square_det _ u hh
    (GeneralLinearGroup.det A)⁻¹
  have fix : conjAut n F c (proj n F x) = proj n F x := by
    rw [conjAut_proj]
    apply congrArg (proj n F)
    apply Subtype.ext
    rw [coe_slConjugation]
    have hg : c * SpecialLinearGroup.toGL x * c⁻¹ = SpecialLinearGroup.toGL x := by
      rw [hc.eq, mul_inv_cancel_right]
    exact congrArg Units.val hg
  let B := A * A * c
  have hd : GeneralLinearGroup.det B = 1 := by
    simp only [B, map_mul, hdet, pow_two]
    group
  have hd' : (B : Matrix (Fin n) (Fin n) F).det = 1 := by
    exact congrArg (fun z : Fˣ => (z : F)) hd
  let b : SpecialLinearGroup (Fin n) F := ⟨(B : Matrix (Fin n) (Fin n) F), hd'⟩
  have hb : SpecialLinearGroup.toGL b = B := Units.ext rfl
  apply IsConj.symm
  apply isConj_iff.mpr
  refine ⟨proj n F b, ?_⟩
  change MulAut.conj (proj n F b) (proj n F x) = _
  rw [← conjAut_toGL, hb, show B = A * A * c from rfl, map_mul, map_mul, hA,
    MulAut.mul_apply, fix]

open TauCeti

/-- TauCeti's type A carrier and AxiomMath's linear flag model of PSL. -/
noncomputable def typeAEquiv (r : ℕ) (q : PrimePower) (hv : (LieTypeIndex.A r q).Valid) :
    ValidLieTypeIndex.Group ⟨.A r q, hv⟩ ≃*
      projectiveSL (r + 1) (GaloisField (LieTypeIndex.A r q).characteristic q.exponent) :=
  (TypeALieIndex.projectiveSpecialLinearEquivGroup r q hv).symm.trans
    (projectiveEquiv _ _)
where
  projectiveEquiv (m : ℕ) (K : Type) [Field K] :
      ProjectiveSpecialLinearGroup (Fin m) K ≃* projectiveSL m K :=
    QuotientGroup.quotientMulEquivOfEq (scalars_eq_center m K).symm

/-- The linear conjugacy test on TauCeti's type A carrier in rank at least two. -/
theorem linear_typeA (r : ℕ) (q : PrimePower) (hv : (LieTypeIndex.A r q).Valid) (hr : 2 ≤ r) :
    ∀ ρ σ : MulAut (ValidLieTypeIndex.Group ⟨.A r q, hv⟩), ⁅σ, ρ⁆ = ρ →
      ∀ t, orderOf t = 2 → IsConj ((ρ * ρ) t) t := by
  let e := typeAEquiv r q hv
  intro ρ σ h t ht
  let j := MulAut.congr e
  have eq : ⁅j σ, j ρ⁆ = j ρ := by rw [← map_commutatorElement, h]
  have hn : 3 ≤ r + 1 := Nat.succ_le_succ hr
  have he := linear_squares hn (j ρ) (j σ) eq (e t) ((e.orderOf_eq _).trans ht)
  rw [← map_mul] at he
  have ht' : e.symm ((j (ρ * ρ)) (e t)) = (ρ * ρ) t := by
    change e.symm (e ((ρ * ρ) (e.symm (e t)))) = _
    rw [e.symm_apply_apply, e.symm_apply_apply]
  simpa only [MulEquiv.coe_toMonoidHom, ht', e.symm_apply_apply] using e.symm.toMonoidHom.map_isConj he

end Doro.Imported
