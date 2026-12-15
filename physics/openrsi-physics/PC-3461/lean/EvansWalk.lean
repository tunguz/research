import EvansStep

/-! Concatenate the checked pieces from x=0 to x=1. The order of pieces,
the covered interval and all endpoint gaps are part of the certificate. -/
open Set
set_option autoImplicit false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1200000
namespace PC3461.Evans.Pack

def Joint (r l : Values) := ∀ j i, |r j i - l j i| ≤ 2^130
instance (r l : Values) : Decidable (Joint r l) := by unfold Joint; infer_instance

inductive Walk (a : Grid) (g : Row) (l : Values) : ℕ → ℕ → Values → Prop
  | start {m r} (w : Window 0 m) (p : Piece 0 m a g l r) : Walk a g l 0 m r
  | step {k m r n z} (prev : Walk a g l k (2*m) r)
      (ok : Joint r n) (w : Window 3 (4*m)) (p : Piece 3 (4*m) a g n z) :
      Walk a g l (k+1) m z

variable {T : System} {a : Grid} {g : Row} {l n r : Values} {v : Vec}
    {k m : ℕ} {j : Fin 5}

theorem Joint.sound (h : Joint r n) (j : Fin 5) (i : Fin 20) :
    |point (r j) i - point (n j) i| ≤ 1/10^80 := by
  have he : |(r j i:ℝ) - (n j i:ℝ)| ≤ 2^130 := by exact_mod_cast h j i
  rw [point, point, ← sub_div, abs_div, abs_of_pos Spos, div_le_iff₀ Spos]
  exact he.trans (by norm_num [S])

theorem Walk.sound (u : Walk a g l k m r) (h : Tracks T a g)
    (hv : Launch T v) (hl : ∀ i, |v i - point (l j) i| ≤ 1/10^120)
    (Y : Trace T v) (D : Fence T) :
    Near Y D (1/(m:ℝ)) (((k:ℝ)+2)*fee) (r j) := by
  induction u with
  | start w p =>
    simpa only [Nat.cast_zero, zero_add, two_mul] using first_step h w p hv hl Y D
  | @step k m r n z prev ok w p ih =>
    have hw : Window 0 (2*m) := ⟨by decide, by have := w.pos; omega, by have := w.cap; omega⟩
    rw [Nat.cast_add_one, show ((k:ℝ)+1+2)*fee = ((k:ℝ)+2)*fee+fee by ring]
    exact ordinary_step h w p Y D (le_add_of_nonneg_left
      (mul_nonneg (by positivity) fee_pos.le)) (ih.next (window_end hw) (ok.sound j))

theorem Walk.terminal (u : Walk a g l k 1 r) (hk : k ≤ 18) (h : Tracks T a g)
    (hv : Launch T v) (hl : ∀ i, |v i - point (l j) i| ≤ 1/10^120)
    (Y : Trace T v) (D : Fence T) (i : Fin 20) :
    |Y.y 1 i - point (r j) i| ≤ 2/10^43 := by
  have hf := u.sound h hv hl Y D i
  rw [Nat.cast_one, div_one] at hf
  apply hf.trans
  have hh : (k:ℝ) ≤ 18 := by exact_mod_cast hk
  exact (mul_le_mul_of_nonneg_left (D.high i) (mul_nonneg (by positivity) fee_pos.le)).trans
    (by unfold fee; linarith)

#print axioms Walk.sound
#print axioms Walk.terminal
end PC3461.Evans.Pack
