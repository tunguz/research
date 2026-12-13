import DoroIntegration.D4Index
import DoroIntegration.D4Diagonal

/-! # Field automorphisms in the pinned projective realization -/

namespace Doro.Imported

open Doro.D4 CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
open CFSG.LocalAnalysis.ComponentInitial CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley

theorem fieldSection_exists {F : Type} [Field F] [Finite F]
    (e : Projective F ≃* adjointGroup .D4 F)
    (hx : ∀ n t, e (projectivePin n false t) = xElement (τ := .D4) (pinIndex n) t)
    (hy : ∀ n t, e (projectivePin n true t) = yElement (τ := .D4) (pinIndex n) t) :
    ∃ L : RingAut F →* MulAut (Projective F), ∀ σ n o t,
      L σ (projectivePin n o t) = projectivePin n o (σ t) := by
  let f (σ : RingAut F) := (e.trans (exactNormalAut .D4 F 1 σ 0)).trans e.symm
  have hf (σ : RingAut F) (n : Node) (o : Bool) (t : F) :
      f σ (projectivePin n o t) = projectivePin n o (σ t) := by
    apply e.injective
    change e (e.symm (exactNormalAut .D4 F 1 σ 0 (e (projectivePin n o t)))) = _
    rw [e.apply_symm_apply]
    cases o
    · rw [hx, hx]
      change exactNormalAut .D4 F 1 σ 0 (adjX .D4 F (pinIndex n) t) =
        adjX .D4 F (pinIndex n) (σ t)
      simpa only [exactPerm, Pi.one_apply, Units.val_one, one_mul]
        using! (exactNormalAut_adjX (τ := .D4) 1 σ 0 (pinIndex n) t)
    · rw [hy, hy]
      change exactNormalAut .D4 F 1 σ 0 (adjY .D4 F (pinIndex n) t) =
        adjY .D4 F (pinIndex n) (σ t)
      simpa only [exactPerm, Pi.one_apply, inv_one, Units.val_one, one_mul]
        using! (exactNormalAut_adjY (τ := .D4) 1 σ 0 (pinIndex n) t)
  refine ⟨{ toFun := f, map_one' := ?_, map_mul' := ?_ }, hf⟩
  · apply projectiveAut_ext
    intro n o t
    rw [hf]
    rfl
  · intro σ τ
    apply projectiveAut_ext
    intro n o t
    rw [MulAut.mul_apply, hf, hf, hf]
    rfl

theorem paired_rootDiag {F : Type} [Field F] [Finite F]
    (e : Projective F ≃* adjointGroup .D4 F)
    (hx : ∀ n t, e (projectivePin n false t) = xElement (τ := .D4) (pinIndex n) t)
    (hy : ∀ n t, e (projectivePin n true t) = yElement (τ := .D4) (pinIndex n) t)
    (d : Fin 4 → Fˣ) :
    PairedToral ((MulAut.congr e).symm (rootDiagAut .D4 F d)) := by
  refine ⟨fun n => d (pinIndex n), ?_⟩
  intro n o t
  apply e.injective
  change e (e.symm (rootDiagAut .D4 F d (e (projectivePin n o t)))) = _
  rw [e.apply_symm_apply]
  cases o
  · rw [hx,hx]
    exact Subtype.ext ((root_diagonal_conjugation .D4 F d).1 (pinIndex n) t)
  · rw [hy,hy]
    exact Subtype.ext ((root_diagonal_conjugation .D4 F d).2.1 (pinIndex n) t)

end Doro.Imported
