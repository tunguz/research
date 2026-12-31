import Turns.ReversalFirstReduction

/-!
# The zero reversal first pole

The first-pole normalization is a common conjugation and a unit scaling.
Both preserve the zero reversal exactly. The shared row for the diagonal
straight block is then the first coordinate row. Either it or the
corresponding column kills the turning block. Dropping the remaining
off-diagonal entry does not change any walk moment.
-/

noncomputable section
namespace Turns.ReversalFirst
open Matrix Reversal.FirstCoord Reversal.Poles

variable {K : Type*} [NormedField K] {δ : K} {B : Walk.Mat K}

private theorem shared_row (hδ : ‖δ‖ < 1)
    (h : Shared !![1,0;0,δ] B 0) : B 0 0 = 0 ∧ B 0 1 = 0 := by
  obtain ⟨l, hl, hb⟩ := h
  have hv := congrFun hl 1
  simp [vecMul, dotProduct, Fin.sum_univ_two] at hv
  have hd : δ ≠ 1 := by intro he; simp [he] at hδ
  have hz : l = 0 := by
    apply (mul_eq_zero.mp (show l*(δ-1) = 0 by rw [mul_sub,mul_one,hv,sub_self])).resolve_right
    exact sub_ne_zero.mpr hd
  constructor
  · simpa [vecMul, dotProduct, Fin.sum_univ_two, hz] using congrFun hb 0
  · simpa [vecMul, dotProduct, Fin.sum_univ_two, hz] using congrFun hb 1

theorem shared_tri (hδ : ‖δ‖ < 1)
    (h : Shared !![1,0;0,δ] B 0 ∨ Shared ( (!![1,0;0,δ] : Walk.Mat K)ᵀ ) Bᵀ (0 : Walk.Mat K)ᵀ) :
    B 0 0 = 0 ∧ B 0 1 * B 1 0 = 0 := by
  rcases h with h | h
  · obtain ⟨h₀,h₁⟩ := shared_row hδ h
    exact ⟨h₀, by rw [h₁,zero_mul]⟩
  · have hT : (!![1,0;0,δ] : Walk.Mat K)ᵀ = !![1,0;0,δ] := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [hT, transpose_zero] at h
    obtain ⟨h₀,h₁⟩ := shared_row hδ h
    exact ⟨h₀, by rw [show B 1 0 = 0 from h₁, mul_zero]⟩

variable {Q : ℚ} {s : K}

theorem drop_off_diagonal (h : Rows Q s !![1,0;0,δ] B 0)
    (hb : B 0 0 = 0 ∧ B 0 1 * B 1 0 = 0) :
    Rows Q s !![1,0;0,δ] !![0,0;0,B 1 1] 0 := by
  have he : Reversal.coords !![1,0;0,δ] B 0 =
      Reversal.coords !![1,0;0,δ] !![0,0;0,B 1 1] 0 := by
    simp [Reversal.coords, trace_fin_two, Matrix.det_fin_two, Matrix.vecMul, dotProduct,
      Fin.sum_univ_two, hb.1, hb.2]
  intro n hn
  rw [← h n hn, ruleOf, ruleOf, Reversal.moment_eq, Reversal.moment_eq, he]

variable [CharZero K] [IsUltrametricDist K] [IsAlgClosed K] [CompleteSpace K] {A : Walk.Mat K}

theorem noBack_to_diagonal (h₃ : ‖(3:K)‖ < 1)
    (hs : s ≠ 0) (hs1 : ‖s‖ < 1) (h : Rows Q s A B 0)
    (ha : ‖A.trace‖ = 1) (hb : ‖B.trace‖ < 1)
    (hd : ‖A.det‖ < 1) (he : ‖B.det‖ < 1) (hg : ‖(A*B).trace‖ < 1) :
    ∃ t δ y : K, t ≠ 0 ∧ Rows Q t !![1,0;0,δ] !![0,0;0,y] 0 := by
  obtain ⟨u,δ,P,hu,hδ,hA,hBC⟩ := first_normalize A B 0 h₃ ha hb (by simp)
    hd he (by simp) hg (by simp) (by simp)
  have hm := scaled_normalize (scaled_of_rows h) u P
  have ht : ‖s/u‖ = ‖s‖ := by rw [norm_div,hu,div_one]
  have ht0 : s/u ≠ 0 := norm_ne_zero_iff.mp (by rw [ht]; exact norm_ne_zero_iff.mpr hs)
  obtain ⟨hu',x,rfl,hp,hx⟩ := exists_transform hδ hBC
  rw [normalize_sub] at hA
  have hexp := rootedExpansion hA hx hBC hp
  have hsh := shared_of_expansion h₃ (ht.trans_lt hs1) hm hx hA hu' hp hexp
  have hz : Reversal.FirstCoord.normalize u P 0 = 0 := by simp [Reversal.FirstCoord.normalize]
  rw [hz, sub_zero] at hA
  rw [hz, hA] at hm hsh
  exact ⟨s/u, _, _, ht0, drop_off_diagonal hm.rows (shared_tri hx.delta hsh)⟩

end Turns.ReversalFirst
