import Turns.ReversalProjectionFluxCancel
import Turns.ReversalPolesFluxLog

/-! # Logarithm of the three straight denominators -/
noncomputable section
namespace Turns.Reversal.Straight.Flux.Ratio

variable {A : Type*} [CommRing A] {a b c f g v r : Graded A} {n : ℤ}

theorem mult_one (hn : 0 ≤ n) (ha : Close n a 1) (hb : Close n b 1) :
    Close n (a*b) 1 := by
  simpa using ha.mul hb (ha.at_left At.one hn) At.one

theorem three_one (hn : 0 ≤ n) (ha : Close n a 1) (hb : Close n b 1)
    (hc : Close n c 1) : Close n (a*b*c) 1 :=
  mult_one hn (mult_one hn ha hb) hc

theorem product_close (hn : 1 ≤ n) (hv : Close n f v) (hf : Close 1 f 1)
    (hr : Close n r 1) (hd : Close 1 a 1)
    (he : g*a = v*r) : Close n f (g*a) ∧ Close 1 g 1 := by
  have hz : At 0 v := hv.at_right hf.at_zero (by omega)
  have hh : Close n f (g*a) := by
    rw [he]
    have hw := (hr.symm.mul_left hz).mono (show n ≤ 0+n by omega)
    rw [mul_one] at hw
    exact hv.trans hw
  exact ⟨hh,Close.cancel_right ((hh.symm.mono hn).trans hf) hd⟩

variable [Algebra ℚ A]
theorem log_product (N : ℕ) (hN : 0 < N) (hv : Close N f v) (hf : Close 1 f 1)
    (hr : Close N r 1) (ha : Close 1 a 1) (hb : Close 1 b 1) (hc : Close 1 c 1)
    (he : g*(a*b*c) = v*r) :
    Close N (logN N f) (logN N g + (logN N a + logN N b + logN N c)) ∧ Close 1 g 1 := by
  have hd := three_one (by decide) ha hb hc
  obtain ⟨hu,hg⟩ := product_close (by omega) hv hf hr hd he
  have hg' := mult_one (by decide) hg hd
  refine ⟨(hu.logN N hf.at_zero hg'.at_zero).trans ?_,hg⟩
  apply (logN_mul N hg hd).trans
  apply (Close.refl _ _).add
  apply (logN_mul N (mult_one (by decide) ha hb) hc).trans
  exact (logN_mul N ha hb).add (Close.refl _ _)

end Turns.Reversal.Straight.Flux.Ratio
