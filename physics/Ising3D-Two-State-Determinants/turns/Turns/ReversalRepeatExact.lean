import Turns.ReversalRepeatWeighted
import Turns.ReversalRepeatVariation
import Turns.ReversalDecayScaled

/-!
# Exact repetition from a prime-three match

The only row identities needed by the contradiction are the weighted bound
at zero defect, integrality before specialization, the formal tensor logarithm
on the J-line, and the scaled matching equations. The variation and the
passage to arbitrarily late rows are both proved here.
-/

namespace Turns.Repeated

open MvPolynomial Filter Topology RepeatDegree

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CharZero K]

/-- We keep the outer univariate variable J separate. The six inner variables
index u,b,d,e,g,i, in this order. -/
abbrev Row (K : Type*) [CommRing K] := Polynomial (MvPolynomial (Fin 6) K)

def weight (i : Fin 6) : ℕ := if i = 3 then 2 else 1

theorem positive_weight (i : Fin 6) : 0 < weight i := by
  unfold weight
  split <;> decide

def FirstVariation (W : ℕ → Row K) : Prop :=
  ∀ n : ℕ, 2 ≤ n → constantCoeff ((W n).coeff 1) =
    -(n : K) / 3 * PowerSeries.coeff (2*n)
      (ct3 (PowerSeries.coeff 1 (PowerSeries.logOf (firstSeries K))))

def IntegralRows (W : ℕ → Row K) : Prop :=
  ∀ n k d, ‖((W n).coeff k).coeff d‖ ≤ 1

def WeightRows (W : ℕ → Row K) : Prop :=
  ∀ n, ∀ d ∈ ((W n).coeff 0).support, n ≤ Finsupp.weight weight d

theorem unit_variation (h₃ : ‖(3 : K)‖ < 1) {W : ℕ → Row K} (hi : FirstVariation W)
    (n : ℕ) (hn : 2 ≤ n) (hmod : ¬ 3 ∣ n) :
    ‖constantCoeff ((W n).coeff 1)‖ = 1 := by
  rw [hi _ hn, variation_value K n hn, norm_neg]
  have hh : ¬ (3 : ℤ) ∣ (n : ℤ) := by exact_mod_cast hmod
  simpa using norm_int_unit h₃ hh

theorem exact_repetition (h₃ : ‖(3 : K)‖ < 1)
    {W : ℕ → Row K} (hi : IntegralRows W) (hw : WeightRows W) (hv : FirstVariation W)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) {x : Fin 6 → K} (hx : ∀ i, ‖x i‖ ≤ r ^ weight i)
    {J s Q : K} (hJ : ‖J‖ < 1) (hs : ‖s‖ < 1)
    (hm : ∀ n : ℕ, 2 ≤ n →
      (W n).eval₂ (eval x) J = Q * (Pressure.z (2*n) : K) * s^(2*n)) : J = 0 := by
  by_contra he
  have hp := norm_pos_iff.mpr he
  have hT := (Decay.scaled_z_even Q hs).eventually_lt_const hp
  have hU := (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr').eventually_lt_const hp
  obtain ⟨k,hk⟩ := eventually_atTop.mp (hT.and hU)
  let n := 3 * (k+1) + 1
  have hn : 2 ≤ n := by dsimp [n]; omega
  have hmod : ¬ 3 ∣ n := by dsimp [n]; omega
  have hD := difference_norm positive_weight hr hr' hx hJ (W n) (hi n)
    (unit_variation h₃ hv n hn hmod)
  obtain ⟨h₁,h₂⟩ := hk n (by dsimp [n]; omega)
  rw [hm n hn] at hD
  exact hD.not_lt (norm_sub_lt h₁
    ((weighted_bound hr hr'.le hx _ (hi n 0) (hw n)).trans_lt h₂))

end Turns.Repeated

