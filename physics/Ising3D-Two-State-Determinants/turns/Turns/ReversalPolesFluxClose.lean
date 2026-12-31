import Turns.ReversalPolesFluxOrder

/-! # Controlled replacement of weighted Laurent coefficients -/
noncomputable section
namespace Turns.Reversal.Straight.Flux
variable {A : Type*} [CommRing A] {a b c d : Graded A} {n m r s k : ℤ}

theorem Close.mono (h : Close n a b) (hm : m ≤ n) : Close m a b :=
  At.mono h hm

theorem Close.refl (n : ℤ) (a : Graded A) : Close n a a := by
  rw [Close,sub_self]; exact At.zero n

theorem Close.symm (h : Close n a b) : Close n b a := by
  rw [Close,← neg_sub]
  exact At.neg h

theorem Close.trans (h : Close n a b) (h' : Close n b c) : Close n a c := by
  rw [Close,← sub_add_sub_cancel a b c]
  exact At.add h h'

theorem Close.add (h : Close n a b) (h' : Close n c d) : Close n (a+c) (b+d) := by
  rw [Close,show a+c-(b+d)=a-b+(c-d) by ring]
  exact At.add h h'

theorem Close.sub (h : Close n a b) (h' : Close n c d) : Close n (a-c) (b-d) := by
  rw [Close,show a-c-(b-d)=a-b-(c-d) by ring]
  exact At.sub h h'

theorem Close.neg (h : Close n a b) : Close n (-a) (-b) := by
  rw [Close,neg_sub_neg]
  exact h.symm

theorem Close.mul_shift (h : Close n a b) (h' : Close m c d)
    (ha : At r a) (hd : At s d) (h₁ : k ≤ n+s) (h₂ : k ≤ r+m) :
    Close k (a*c) (b*d) := by
  rw [Close,show a*c-b*d=(a-b)*d+a*(c-d) by ring]
  exact At.add (At.mul_le h hd h₁) (At.mul_le ha h' h₂)

theorem Close.mul (h : Close n a b) (h' : Close n c d)
    (ha : At 0 a) (hd : At 0 d) : Close n (a*c) (b*d) :=
  h.mul_shift h' ha hd (by omega) (by omega)

theorem Close.mul_left (h : Close n c d) (ha : At r a) : Close (r+n) (a*c) (a*d) := by
  rw [Close,← mul_sub]
  exact At.mul ha h

theorem Close.mul_right (h : Close n a b) (hd : At s d) : Close (n+s) (a*d) (b*d) := by
  rw [Close,← sub_mul]
  exact At.mul h hd

theorem Close.at_left (h : Close n a b) (hb : At m b) (hm : m ≤ n) : At m a := by
  rw [← sub_add_cancel a b]
  exact At.add (h.mono hm) hb

theorem Close.at_right (h : Close n a b) (ha : At m a) (hm : m ≤ n) : At m b :=
  h.symm.at_left ha hm

theorem Close.at_zero (h : Close 1 a 1) : At 0 a :=
  h.at_left At.one (by decide)

theorem Close.pow (h : Close n a b) (d : ℕ) (ha : At 0 a) (hb : At 0 b) :
    Close n (a^d) (b^d) := by
  induction d with
  | zero => rw [pow_zero,pow_zero]; exact Close.refl n (1 : Graded A)
  | succ d ih =>
    rw [pow_succ,pow_succ]
    exact ih.mul h (ha.pow_zero d) hb

theorem Close.sum {ι : Type*} {s : Finset ι} {p q : ι → Graded A}
    (hp : ∀ i ∈ s, Close n (p i) (q i)) :
    Close n (∑ i ∈ s, p i) (∑ i ∈ s, q i) := by
  rw [Close,← Finset.sum_sub_distrib]
  exact At.sum hp

theorem Close.coeff_eq (h : Close n a b) (j : ℕ) (i : ℤ) (hi : i + 4*j < n) :
    (PowerSeries.coeff j a).coeff i = (PowerSeries.coeff j b).coeff i := by
  have hv := h j i hi
  rwa [map_sub,HahnSeries.coeff_sub,sub_eq_zero] at hv

theorem Close.logN [Algebra ℚ A] (h : Close n a b) (N : ℕ) (ha : At 0 a) (hb : At 0 b) :
    Close n (Flux.logN N a) (Flux.logN N b) := by
  apply Close.sum
  intro j _
  exact (((Close.refl n 1).sub h).pow (j+1) (At.one.sub ha) (At.one.sub hb)
    |>.mul_left (At.left_scalar _)).mono (by omega)

end Turns.Reversal.Straight.Flux
