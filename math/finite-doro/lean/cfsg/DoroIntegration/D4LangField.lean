import DoroIntegration.D4Index
import CFSG.LocalAnalysis.ComponentInitial.FieldFiniteAutomorphism

/-! A nonidentity field involution on the pinned group is the half-degree
power of Frobenius. In particular the field has at least four elements. -/

namespace Doro.Imported.D4Lang

open Doro.D4 CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
open CFSG.LocalAnalysis.ComponentInitial

variable {K : Type} [Field K] [Finite K]

theorem half_power (f : MulAut (Projective K)) (hf : FieldAction f)
    (hn : f ≠ 1) (hs : f*f = 1)
    (e : Projective K ≃* adjointGroup .D4 K)
    (hx : ∀ n t, e (projectivePin n false t) = xElement (τ := .D4) (pinIndex n) t) :
    ∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧ Nat.card K = p ^ (k + k) ∧
      ∀ n o t, f (projectivePin n o t) = projectivePin n o (t ^ p ^ k) := by
  classical
  obtain ⟨σ, hσ⟩ := hf
  have hsσ : σ * σ = 1 := by
    apply RingEquiv.ext
    intro t
    change σ (σ t) = t
    have h : projectivePin .a false (σ (σ t)) = projectivePin .a false t := by
      rw [← hσ, ← hσ, ← MulAut.mul_apply, hs, MulAut.one_apply]
    have hc := congrArg e h
    rw [hx, hx] at hc
    exact xOp_injective (τ := .D4) (pinIndex .a)
      (congrArg (fun u : adjointGroup .D4 K => (u.val : Module.End K (RootModule .D4 K))) hc)
  have hnσ : σ ≠ 1 := by
    intro h
    apply hn
    apply projectiveAut_ext
    intro n o t
    rw [hσ, h]
    rfl
  let _ : Fintype K := Fintype.ofFinite K
  let p := ringChar K
  let _ : CharP K p := ringChar.charP K
  obtain ⟨n, hp, hK⟩ := FiniteField.card K p
  rw [← Nat.card_eq_fintype_card] at hK
  obtain ⟨φ, hφ, hord, htop, -⟩ :=
    finite_field_automorphism_fixed_field_cardinality hp n.pos hK
  have hfin : IsOfFinOrder φ := orderOf_pos_iff.mp (by rw [hord]; exact n.pos)
  have hmem : σ ∈ Subgroup.zpowers φ := by rw [htop]; exact Subgroup.mem_top _
  obtain ⟨m, hm⟩ := hfin.mem_powers_iff_mem_zpowers.mpr hmem
  let k := m % orderOf φ
  have hk : φ ^ k = σ := (pow_mod_orderOf φ m).trans hm
  have hkpos : 1 ≤ k := by
    by_contra! hh
    rw [show k = 0 by omega, pow_zero] at hk
    exact hnσ hk.symm
  have hklt : k < orderOf φ := Nat.mod_lt m hfin.orderOf_pos
  have hdiv := orderOf_dvd_of_pow_eq_one (x := φ) (n := k+k)
    (by rw [pow_add, hk, hsσ])
  have hhalf : (n : ℕ) = k + k := by
    obtain ⟨d, hd⟩ := hdiv
    rcases d with _ | _ | d
    · simp at hd; omega
    · simpa [hord] using hd.symm
    · have hle : 2 * orderOf φ ≤ k + k := by
        rw [hd, mul_comm 2]
        exact Nat.mul_le_mul_left _ (by omega)
      omega
  refine ⟨p,k,hp,hkpos,by rw [hK,hhalf],?_⟩
  intro node o t
  rw [hσ, ← hk]
  apply congrArg (projectivePin node o)
  suffices ∀ j : ℕ, (φ ^ j) t = t ^ p ^ j from this k
  intro j
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ' φ, RingAut.mul_apply, hφ, ih, ← pow_mul, pow_succ]

end Doro.Imported.D4Lang
