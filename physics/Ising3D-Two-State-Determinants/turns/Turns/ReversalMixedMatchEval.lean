import Turns.ReversalMixedAuxSolutionSum

/-! # Evaluating an integral series on the open unit disk -/
noncomputable section
namespace Turns.ReversalMixed.Match
open Reversal.Poles PowerSeries
open scoped PowerSeries.WithPiTopology

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  (t : integers K) (ht : residue t = 0)

private theorem eval_exists (t : integers K) (ht : residue t = 0) :
    ∃ e : (integers K)⟦X⟧ →+* integers K,
      (∀ a, e (C a) = a) ∧ e X = t ∧ Continuous e ∧
      ∀ f, HasSum (fun n : ℕ => (integers K).subtype (coeff n f * t^n)) ((integers K).subtype (e f)) := by
  let := Implicit.integral_linear (K := K)
  let := Implicit.integral_complete (K := K)
  have ha : HasEval t := tendsto_pow_atTop_nhds_zero_of_norm_lt_one
    (show ‖t‖ < 1 from (valnorm_lt t).mp ht)
  let φ := eval₂Hom (φ := RingHom.id (integers K)) continuous_id ha
  have hφ : ⇑φ = eval₂ (RingHom.id (integers K)) t := coe_eval₂Hom continuous_id ha
  refine ⟨φ,?_,?_,?_,?_⟩
  · intro a
    rw [hφ,eval₂_C]
    rfl
  · rw [hφ,eval₂_X]
  · rw [hφ]
    exact continuous_eval₂ (φ := RingHom.id (integers K)) continuous_id ha
  · intro f
    rw [hφ]
    exact (hasSum_eval₂ (φ := RingHom.id (integers K)) continuous_id ha f).map
      (integers K).subtype continuous_subtypeVal

def eval : (integers K)⟦X⟧ →+* integers K := (eval_exists t ht).choose

@[simp] theorem eval_C (a : integers K) : eval t ht (C a) = a :=
  (eval_exists t ht).choose_spec.1 a

@[simp] theorem eval_X : eval t ht X = t := (eval_exists t ht).choose_spec.2.1

theorem eval_continuous : Continuous (eval t ht) := (eval_exists t ht).choose_spec.2.2.1

theorem eval_sum (f : (integers K)⟦X⟧) : HasSum
    (fun n : ℕ => (integers K).subtype (coeff n f * t^n)) ((integers K).subtype (eval t ht f)) :=
  (eval_exists t ht).choose_spec.2.2.2 f

theorem eval_sum' (f : (integers K)⟦X⟧) : HasSum
    (fun n : ℕ => (integers K).subtype (t^n * coeff n f)) ((integers K).subtype (eval t ht f)) :=
  (eval_sum t ht f).congr_fun (fun n => by rw [mul_comm])

end Turns.ReversalMixed.Match
