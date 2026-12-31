import Turns.ReversalFirstEndpoint
import Turns.ReversalFirstCoordRows

/-! # From the eight invariant bounds to a normalized first pole -/

noncomputable section
namespace Turns.ReversalFirst
open Matrix CyclicAlgebra Reversal.FirstCoord Reversal.Poles IsUltrametricDist

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

private theorem trace_small {B : Walk.Mat K} (h : ∀ i j, ‖B i j‖ < 1) : ‖B.trace‖ < 1 := by
  rw [trace_fin_two]
  exact (norm_add_le_max _ _).trans_lt (max_lt (h _ _) (h _ _))

private theorem product_small {B C : Walk.Mat K} (h : ∀ i j, ‖B i j‖ < 1 ∧ ‖C i j‖ < 1) :
    ‖(B*C).trace‖ < 1 := by
  apply trace_small
  intro i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  apply (norm_add_le_max _ _).trans_lt
  apply max_lt <;> rw [norm_mul] <;>
    exact (mul_le_of_le_one_left (norm_nonneg _) (h _ _).1.le).trans_lt (h _ _).2

variable [CharZero K] {A B C : Walk.Mat K} {Q : ℚ} {s : K}

/-- A normalized representative, with the same rational pressure scale
and the same norm of its variable. -/
theorem normalized [IsAlgClosed K] (h₃ : ‖(3:K)‖ < 1) (h : Rows Q s A B C)
    (ha : ‖A.trace‖ = 1) (hb : ‖B.trace‖ < 1) (hr : ‖C.trace/2‖ < 1)
    (hd : ‖A.det‖ < 1) (he : ‖B.det‖ < 1)
    (hg : ‖(A*B).trace‖ < 1) (hh : ‖(A*C).trace‖ < 1) (hi : ‖(B*C).trace‖ < 1) :
    ∃ (t : K) (A B C : Walk.Mat K) (x : Parameters K),
      ‖t‖ = ‖s‖ ∧ Rows Q t A B C ∧ A - C = !![1,0;0,x.δ] ∧
      (∀ i j, ‖B i j‖ < 1 ∧ ‖C i j‖ < 1) ∧
      IsUnit (1 - U₀ (2/(1-x.δ)) * couple C B).det ∧
      transform (U₀ (2/(1-x.δ))) (couple C B) = x.block ∧ x.Small := by
  have hc : ‖C.trace‖ < 1 := by simpa only [norm_div, Leading.norm_two h₃, div_one] using hr
  have hf : ‖C.det‖ < 1 := by
    rw [← det_reversal (scaled_of_rows h).two, norm_mul, Leading.norm_two h₃, one_mul, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hr (by decide)
  obtain ⟨u,δ,P,hu,hδ,hK,hBC⟩ := first_normalize A B C h₃ ha hb hc hd he hf hg hh hi
  obtain ⟨hu',x,rfl,ht,hx⟩ := exists_transform hδ hBC
  rw [normalize_sub] at hK
  exact ⟨s/u,_,_,_,x,by rw [norm_div,hu,div_one],
    (scaled_normalize (scaled_of_rows h) u P).rows,hK,hBC,hu',ht,hx⟩

omit [CharZero K] in
/-- Entry bounds give precisely the four inequalities at the start of
the second rescaling in the shared-eigenvalue argument. -/
theorem small_shared {δ : K} (h₃ : ‖(3:K)‖ < 1) (hδ : ‖δ‖ < 1)
    (hs : ∀ i j, ‖B i j‖ < 1 ∧ ‖C i j‖ < 1) :
    ‖δ+C.trace‖ < 1 ∧ ‖C.trace/2‖ < 1 ∧ ‖B.trace‖ < 1 ∧ ‖(B*C).trace‖ < 1 := by
  have hc : ‖C.trace‖ < 1 := trace_small (fun i j => (hs i j).2)
  rw [norm_div, Leading.norm_two h₃, div_one]
  exact ⟨(norm_add_le_max _ _).trans_lt (max_lt hδ hc),hc,
    trace_small (fun i j => (hs i j).1),product_small hs⟩

end Turns.ReversalFirst
