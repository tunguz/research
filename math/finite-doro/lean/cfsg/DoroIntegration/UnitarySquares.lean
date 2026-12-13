import DoroIntegration.Screen
import DoroIntegration.UnitaryMatrix
import CFSG.LocalAnalysis.QuasithinUnique.SQTK.UnitaryTauCeti
import CFSG.LocalAnalysis.ComponentInitial.UnitaryHigherPrimeFormRealization

/-!
# Unitary involution fusion for the full twisted A family

The field homomorphism kills commutators. The resulting automorphism is
conjugation by a unitary matrix A. On an involution, we can replace A² by
a special unitary matrix because the centralizer realizes the inverse of
its determinant. This gives the required fusion without a restriction on
the diagonal index.
-/

namespace Doro.Imported

open Matrix TauCeti
open CFSG.LocalAnalysis.ComponentInitial CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher
open CFSG.ClassicalGroups.UnitaryFlag CFSG.Assembly.LowTwoRank
open CFSG.RankThree.PartOne.OutStructure
open scoped commutatorElement

private theorem identity_gram {K : Type} [Field K] {n : ℕ} :
    IsPrimeFormGram (1 : GL (Fin n) K) := by
  constructor
  · exact transpose_one
  · intro i j
    rw [Units.val_one, Matrix.one_apply]
    split <;> simp

theorem unitary_squares {p f n : ℕ} {K : Type} [Field K] (h : UnitaryFieldData p f K)
    (hn : 3 ≤ n) (hq : ¬ (n = 3 ∧ p ^ f = 2)) :
    ∀ r s : MulAut (primeFormP h (1 : Matrix (Fin n) (Fin n) K)), ⁅s, r⁆ = r →
      ∀ t, orderOf t = 2 → IsConj ((r * r) t) t := by
  intro r s hr t ht
  have : Finite K := h.finite
  have hC : IsPrimeFormGram (1 : GL (Fin n) K) := identity_gram
  have hd : r ∈ primeFormD h (1 : Matrix (Fin n) (Fin n) K) := by
    have hh := ker_primeFormFieldFactor h hC hn hq
    have hker : r ∈ (primeFormFieldFactor h hC hn hq).ker := by
      rw [MonoidHom.mem_ker, ← hr, map_commutatorElement]
      exact commutatorElement_eq_one_iff_commute.mpr (ringAut_comm K _ _)
    rw [hh] at hker
    exact hker
  obtain ⟨A, hA⟩ := hd
  -- Lift the involution to a special unitary matrix whose square is scalar.
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective t
  have hx : x * x ∈ normOneScalars h (gramSU h (1 : Matrix (Fin n) (Fin n) K)) n := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, ← pow_two]
    have hx2 := pow_orderOf_eq_one (x : primeFormP h (1 : Matrix (Fin n) (Fin n) K))
    rw [ht] at hx2
    exact hx2
  obtain ⟨u, _, _, hu⟩ := mem_normOneScalars.mp hx
  have hnrm : h.norm (((GeneralLinearGroup.det A.val)⁻¹ : Kˣ) : K) = 1 := by
    rw [Units.val_inv_eq_inv_val, norm_inv_eq]
    exact (congrArg Inv.inv (norm_det_eq_one h 1 A.2)).trans inv_one
  obtain ⟨c, hc, comm, det⟩ := unitary_centralizer_det h (by omega) x.val x.2.1 u hu
    (GeneralLinearGroup.det A.val)⁻¹ hnrm
  -- C fixes the involution, and A²C has determinant one.
  let C : primeFormUnitary h (1 : Matrix (Fin n) (Fin n) K) := ⟨c, hc⟩
  let P := primeFormP h (1 : Matrix (Fin n) (Fin n) K)
  have fix : primeFormConjHom h _ C (x : P) = (x : P) := by
    rw [primeFormConjHom_mk]
    apply congrArg (fun g : gramSU h (1 : Matrix (Fin n) (Fin n) K) => (g : P))
    apply Subtype.ext
    change c * x.val * c⁻¹ = x.val
    rw [comm.eq, mul_inv_cancel_right]
  let B := A * A * C
  have hdB : GeneralLinearGroup.det B.val = 1 := by
    change GeneralLinearGroup.det (A.val * A.val * c) = 1
    rw [map_mul, map_mul, det, pow_two]
    group
  let b : gramSU h (1 : Matrix (Fin n) (Fin n) K) :=
    ⟨B.val, B.2, congrArg (fun z : Kˣ => (z : K)) hdB⟩
  apply IsConj.symm
  apply isConj_iff.mpr
  refine ⟨(b : P), ?_⟩
  change MulAut.conj (b : P) (x : P) = _
  rw [← primeFormConjHom_eq_conj]
  change primeFormConjHom h _ (A * A * C) (x : P) = _
  rw [map_mul, map_mul, hA, MulAut.mul_apply, fix]

theorem unitary_entry_all {B : Type} [Group B] {n p f : ℕ}
    (model : StatedClassicalModel B .PSU n p f) : Entry B := by
  obtain ⟨⟨hp, hf, hn, hsmall⟩, K, _, _, hK, ⟨e⟩⟩ := model
  have field : UnitaryFieldData p f K := ⟨hp, hf, by rw [hK, ← pow_mul, mul_comm]⟩
  have hq : ¬ (n = 3 ∧ p ^ f = 2) := by
    rintro ⟨rfl, h⟩
    exact hsmall (by rw [h])
  obtain ⟨j⟩ := nonempty_primeFormP_mulEquiv field (identity_gram (n := n))
  let E : B ≃* primeFormP field (1 : Matrix (Fin n) (Fin n) K) :=
    (e.trans (unitaryPSUEquiv field (by omega)).symm).trans j.symm
  apply entry_of_squares
  intro r s hr t ht
  let J := MulAut.congr E
  have eq : ⁅J s, J r⁆ = J r := by rw [← map_commutatorElement, hr]
  have he := unitary_squares field hn hq (J r) (J s) eq (E t) ((E.orderOf_eq _).trans ht)
  rw [← map_mul] at he
  have ht' : E.symm ((J (r * r)) (E t)) = (r * r) t := by
    change E.symm (E ((r * r) (E.symm (E t)))) = _
    rw [E.symm_apply_apply, E.symm_apply_apply]
  simpa only [MulEquiv.coe_toMonoidHom, ht', E.symm_apply_apply] using
    E.symm.toMonoidHom.map_isConj he

theorem unitary_twistedA_all (r : ℕ) (q : PrimePower) (hv : (LieTypeIndex.twistedA r q).Valid) :
    Entry (ValidLieTypeIndex.Group ⟨.twistedA r q, hv⟩) :=
  unitary_entry_all (CFSG.QuasithinUnique.SQTK.statedClassicalModel_twistedA
    r q hv (MulEquiv.refl _))

end Doro.Imported
