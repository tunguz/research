import Turns.ReversalMomentProject
import Turns.ReversalMomentScale
import Turns.ReversalMomentUpper
import Turns.ReversalMomentImplicit
import Turns.ReversalMomentAxisLift
import Turns.ReversalMomentResidueWeight

/-!
# The last pole, from the two lowest weights through the exact contradiction

The local expansion interface separates Laurent coefficient extraction from
the valuation arguments. It has no hypothesis of vanishing principal parts,
no fixed maximum index and no hypotheses concerning any Ising coefficients.
-/
noncomputable section
namespace Turns.ReversalMoment

open Filter Reversal.Poles Walk LastPole
open scoped PowerSeries

variable {K : Type} [NormedField K] [IsUltrametricDist K] [CharZero K]
variable {Y : Pt K} {ι : Type} {p e b γ : K}

def pairWeight (S : Scale p e b γ) (k : ℕ) : K :=
  if k = 1 then 0 else logCT (S.P : K) (S.E : K) (S.B : K) (S.G : K) (k+2)

/-- Coefficients through weight k+2. Terms of higher weight are absorbed
into W, whose reduction is prescribed only for k ≥ 2 prime to three.
The field K is used for all infinite sums. -/
structure Weights (D : LogData Y ι) (S : Scale p e b γ) where
  R : Type
  [rRing : CommRing R]
  A : Root R
  L : R →+ K
  μ : ℝ
  μ_nonneg : 0 ≤ μ
  μ_lt : μ < 1
  bound : Bound A L ‖S.χ‖ μ 1
  improved : residue S.P = 0 → residue S.E = 0 →
    ∃ ε, 0 ≤ ε ∧ ε < 1 ∧ Bound A L ‖S.χ‖ ε ε
  initial : ‖L A.a₀ + S.χ^2 * ((2*S.P+4*S.E : integers K) : K)‖ < ‖S.χ‖^2
  v : (ClosedResidue K)⟦X⟧
  v_zero : PowerSeries.constantCoeff v = 1
  H : ℕ → (Inactive (ClosedResidue K) →+ ClosedResidue K)
  W : ℕ → integers K
  single : ∀ k, 2 ≤ k → ¬3 ∣ k →
    residue (W k) = upper (residue S.P) (residue S.E) v H k
  extraction : ∀ k : ℕ, 0 < k → ¬3 ∣ k → HasSum (fun i => (D.f i).coeff (-(k : ℤ)))
    (lower A L k + S.χ^(k+2) * ((W k : K) + pairWeight S k))

attribute [instance] Weights.rRing

variable {S : Scale p e b γ} {D : LogData Y ι}

theorem Weights.upper_zero (w : Weights D S)
    (hp : 2*residue S.P + 4*residue S.E = 0) {k : ℕ} (hk : 2 ≤ k)
    (hn : ¬3 ∣ k) (hlo : ‖lower w.A w.L k‖ < ‖S.χ‖^(k+2))
    (hz : HasSum (fun i => (D.f i).coeff (-(k : ℤ))) 0) :
    upper (residue S.P) (residue S.E) w.v w.H k +
      pairCT (residue S.E) (residue S.B) (residue S.G) (k+2) = 0 := by
  obtain ⟨u,hu,hu'⟩ := logCT_lift (integers K).subtype residue S.P S.E S.B S.G hp (k+2)
  have hw : pairWeight S k = (u : K) := by
    rw [pairWeight, ite_eq_right (by omega : k ≠ 1)]
    exact hu.symm
  have h := (w.extraction k (by omega) hn).unique hz
  rw [hw] at h
  have h' : residue (w.W k + u) = 0 := S.kill_upper h hlo
  rwa [map_add, w.single _ hk hn, hu'] at h'

theorem Weights.impossible [CompleteSpace K] (w : Weights D S)
    (h₃ : ‖(3:K)‖ < 1)
    (hz : ∀ k : ℕ, 0 < k → HasSum (fun i => (D.f i).coeff (-(k : ℤ))) 0) : False := by
  have := residue_char h₃
  have hp : 2 * residue S.P + 4 * residue S.E = 0 := by
    have h := (w.extraction 1 (by decide) (by decide)).unique (hz 1 (by decide))
    apply S.first w.bound w.μ_nonneg w.μ_lt w.initial (x := w.W 1)
    simpa only [pairWeight,ite_true,add_zero] using h
  obtain ⟨t,ht,ht'⟩ := ((eventually_gt_atTop 0).and
    (w.bound.three_indices S.pos w.μ_nonneg w.μ_lt h₃)).exists
  have hpe : residue S.E = 0 ∧ residue S.P = 0 := by
    apply kill_pe _ _ _ _ hp w.v w.v_zero w.H t ht
    intro ℓ hℓ
    have hl : 0 < ℓ := by omega
    have hm : 0 < ℓ*3^t := by positivity
    have hd : 3^t ∣ ℓ*3^t := dvd_mul_left _ _
    have hd₃ : 3 ∣ ℓ*3^t := dvd_trans (dvd_pow_self 3 ht.ne') hd
    have hk : 2 ≤ 2*(ℓ*3^t)-2 := by omega
    have nk : ¬ 3 ∣ 2*(ℓ*3^t)-2 := by omega
    have hx : 2*(ℓ*3^t)-2+2 = 2*(ℓ*3^t) := by omega
    have hn := w.upper_zero hp hk nk (by rw [hx]; exact ht' _ hm hd) (hz _ (by omega))
    rwa [hx] at hn
  obtain ⟨ε,hε,hε',he⟩ := w.improved hpe.2 hpe.1
  have hbg : residue S.B = 0 ∧ residue S.G = 0 := by
    apply tail_zero_of_pairCT
    apply eventually_atTop.1
    filter_upwards [eventually_ge_atTop 2, he.tail S.pos hε hε'] with k hk hlt hn
    have hh := w.upper_zero hp hk hn hlt (hz _ (by omega))
    rwa [hpe.1,hpe.2,upper_tail w.v w.H hk,zero_add] at hh
  exact (show ¬(residue S.P ≠ 0 ∨ residue S.E ≠ 0 ∨
      residue S.B ≠ 0 ∨ residue S.G ≠ 0) by simp [hpe.1,hpe.2,hbg.1,hbg.2]) S.active

end Turns.ReversalMoment
