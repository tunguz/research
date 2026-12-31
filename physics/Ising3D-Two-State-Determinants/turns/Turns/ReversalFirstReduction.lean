import Turns.ReversalFirstNormal
import Turns.ReversalFirstExpansion

/-! # The complete first-pole reduction to a shared eigenvalue -/

noncomputable section
namespace Turns.ReversalFirst
open Matrix Reversal.Poles

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CharZero K]
  [IsAlgClosed K] [CompleteSpace K] {A B C : Walk.Mat K} {Q : ℚ} {s : K}

/-- Under the first-pole invariant bounds and all scaled pressure rows, a
unit rescaling and one basis change put the triple (possibly transposed)
in the shared-eigenvalue locus. No word-series identity or auxiliary
coefficient bounds occur among the hypotheses. -/
theorem to_shared (h₃ : ‖(3:K)‖ < 1)
    (hs : s ≠ 0) (hs1 : ‖s‖ < 1) (h : Rows Q s A B C)
    (ha : ‖A.trace‖ = 1) (hb : ‖B.trace‖ < 1) (hr : ‖C.trace/2‖ < 1)
    (hd : ‖A.det‖ < 1) (he : ‖B.det‖ < 1)
    (hg : ‖(A*B).trace‖ < 1) (hh : ‖(A*C).trace‖ < 1) (hi : ‖(B*C).trace‖ < 1) :
    ∃ (t : K) (A B C : Walk.Mat K) (δ : K),
      t ≠ 0 ∧ ‖t‖ = ‖s‖ ∧ Rows Q t A B C ∧ A - C = !![1,0;0,δ] ∧ ‖δ‖ < 1 ∧
      ‖δ+C.trace‖ < 1 ∧ ‖C.trace/2‖ < 1 ∧ ‖B.trace‖ < 1 ∧ ‖(B*C).trace‖ < 1 ∧
      ∃ l : K, (![1,l] ᵥ* (A+C) = ![1,l] ∧ ![1,l] ᵥ* B = 0) ∨
               (![1,l] ᵥ* (Aᵀ+Cᵀ) = ![1,l] ∧ ![1,l] ᵥ* Bᵀ = 0) := by
  obtain ⟨t,D,E,G,x,ht,hrows,hK,hBC,hu,hp,hx⟩ := normalized h₃ h ha hb hr hd he hg hh hi
  have ht0 : t ≠ 0 := norm_ne_zero_iff.mp (by rw [ht]; exact norm_ne_zero_iff.mpr hs)
  have ht1 : ‖t‖ < 1 := ht.trans_lt hs1
  obtain ⟨hx',hr',hb',hi'⟩ := small_shared h₃ hx.delta hBC
  refine ⟨t,D,E,G,x.δ,ht0,ht,hrows,hK,hx.delta,hx',hr',hb',hi',?_⟩
  have hexp := rootedExpansion hK hx hBC hp
  rcases shared_of_expansion h₃ ht1 (scaled_of_rows hrows) hx hK hu hp hexp with
    ⟨l,hl⟩ | ⟨l,hl⟩
  · exact ⟨l, .inl hl⟩
  · exact ⟨l, .inr hl⟩

end Turns.ReversalFirst
