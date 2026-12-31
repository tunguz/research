import Turns.ReversalMomentWeights
import Turns.ReversalMomentChart

/-!
# Application of the three-moment test to a normalized third pole

The remaining expansion obligation is a local identity about the
reduced polynomials in seven parameters. It is independent of Q,s
and of the Ising model's pressure coefficients.
-/
noncomputable section
namespace Turns.ReversalMoment
open Reversal.Poles Walk LastPole

def Extraction (K : Type) [NormedField K] [IsUltrametricDist K] [CharZero K] : Prop :=
    ∀ (r j q p e g b : K), Small r j q p e g b →
      ∀ S : Scale p e b (2*g), ∃ (ι : Type) (D : LogData (Tensor.point r j q p e g b) ι),
        Nonempty (Weights D S)

variable {K : Type} [NormedField K] [CharZero K] [IsUltrametricDist K]
    [CompleteSpace K] [IsAlgClosed K]

theorem third_chart {Q : ℚ} (hq : Q ≠ 0) {s : K} {A B C : Mat K}
    (hs : s ≠ 0) (hs' : ‖s‖ < 1) (hr : Rows Q s A B C)
    {r j q p e g b : K} (hc : compressed A B C = Tensor.point r j q p e g b)
    (hsmall : Small r j q p e g b) (h₃ : ‖(3:K)‖ < 1) (hext : Extraction K) :
    False := by
  have hne := Exact.not_all_zero hq hs hr hc
  obtain ⟨hx,hj,hq',hp,he,hg,hb⟩ := hsmall
  have hg' : ‖2*g‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (by simpa using IsUltrametricDist.norm_natCast_le_one K 2)).trans_lt hg
  obtain ⟨S⟩ := ReversalMoment.exists_scale hp he hb hg' (by simpa using hne)
  obtain ⟨ι,D,⟨w⟩⟩ := hext r j q p e g b ⟨hx,hj,hq',hp,he,hg,hb⟩ S
  apply w.impossible h₃
  intro k hk
  have h := LogData.project (Q := Q) (s := s) (A := A) (B := B) (C := C)
    (ι := ι) (k := k)
  rw [hc] at h
  exact h D hs' hr hk

theorem third {Q : ℚ} (hq : Q ≠ 0) {s : K} {A B D : Mat K} {p : Pt (integers K)}
    (h : Normalized Q s A B D p) (hs : ‖s‖ < 1) (hS : ThirdCase p)
    (h3 : ‖(3:K)‖ < 1) (hext : Extraction K) : False := by
  obtain ⟨s',A',B',D',r,j,q,p,e,g,b,hs',hs'',hr,hc,hsmall⟩ := chart h hs hS h3
  exact third_chart hq hs' hs'' hr hc hsmall h3 hext

end Turns.ReversalMoment
