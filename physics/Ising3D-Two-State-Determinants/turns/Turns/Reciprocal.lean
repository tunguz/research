import Turns.ReciprocalLift
import Turns.ReciprocalEval
import Turns.ReciprocalMoment
import Turns.Identity
import Turns.UnitParity
import Turns.ReciprocalCanonical

/-!
# Reciprocal spinor obstructions for the cubic pressure

The Laurent moments of the three-weight model are verified through order
twelve by signed walk recursion. Gauge reduction and the quadratic moment
extend this verification to the original five-weight family at any putative
fit. The matching criterion compares the actual series in all degrees,
including odd powers and the constant term.

The canonical example, the exceptional-line exclusions, and the two
existence claims at orders eleven and nine are unconditional.
The general obstruction lemmas in this file take the indicated resultant gcd
checks as hypotheses. The exact counts of surviving ratios likewise take the
residual polynomial checks as hypotheses.
-/

noncomputable section
namespace Turns.Reciprocal

def samples {R : Type} (H : ℕ → R) : Chart R := ⟨H 4, H 6, H 8, H 10, H 12⟩

theorem walk_two {R : Type} [CommRing R] (a b c : R) :
    walk (numeric a b c) 2 = 0 := by
  rw [eval_walk _ _ _ (by decide) (by decide), row2]
  rfl

set_option maxHeartbeats 3000000 in
theorem verified_traces {R : Type} [CommRing R] (a b c : R) :
    samples (walk (numeric a b c)) = Chart.traces a b c := by
  simp only [samples, Chart.traces, Chart.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [eval_walk _ _ _ (by decide) (by decide)] <;>
    norm_num [row4, row6, row8, row10, row12, evalRow, monomial, degree] <;> ring

open Turns.Walk (Blocks moment ctLogDet IsingIdentity)
open Gauge (full)

/-- Normalized Laurent moments of a six-ray transfer rule. -/
def moments (T : Blocks ℂ) := samples fun n => moment T n / 12

theorem reduced_moments (a b c : ℂ) : moments (full a b c 0 0) = Chart.traces a b c := by
  rw [← verified_traces]
  simp only [moments, samples, Chart.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    exact (Pauli.walk_eq_moment _ _ _ _ (by decide) (by decide)).symm

theorem full_reduction (a b c d e l : ℂ) (hl : l ≠ 0)
    (h₂ : -l * moment (full a b c d e) 2 / 2 = 0) :
    d = 0 ∧ ∃ b' c', moments (full a b c d e) = Chart.traces a b' c' := by
  obtain ⟨hd, b', c', h⟩ := Pauli.full_moment_to_numeric a b c d e l hl h₂
  refine ⟨hd, b', c', ?_⟩
  rw [← verified_traces]
  simp only [moments, samples, Chart.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> exact (h _ (by decide) (by decide)).symm

/-- Agreement of the scaled constant-term trace logarithm with the cubic
pressure in all degrees through N, including the constant term. -/
def Fits (T : Blocks ℂ) (l : ℂ) (N : ℕ) : Prop :=
  ∀ n ≤ N, PowerSeries.coeff n (l • ctLogDet T) = (Pressure.coeff n : ℂ)

theorem fits_of_identity {T : Blocks ℂ} {l : ℂ} (h : IsingIdentity l T) (N : ℕ) :
    Fits T l N := by
  intro n _
  rw [h, PowerSeries.coeff_map]
  simp [Pressure.coeff]

theorem fits_iff_moments (T : Blocks ℂ) (l : ℂ) (N : ℕ) :
    Fits T l N ↔ ∀ n, 0 < n → n ≤ N → -l * moment T n = (n : ℂ) * (Pressure.coeff n : ℂ) := by
  have eq (n : ℕ) : PowerSeries.coeff (n+1) (l • ctLogDet T) = (Pressure.coeff (n+1) : ℂ)
      ↔ -l * moment T (n+1) = ((n+1 : ℕ) : ℂ) * (Pressure.coeff (n+1) : ℂ) := by
    have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    rw [PowerSeries.coeff_smul, smul_eq_mul, ← mul_right_inj' hn, mul_left_comm, Walk.ct_mul,
      mul_neg, ← neg_mul, Nat.cast_add, Nat.cast_one]
  constructor
  · intro h n hn hN
    cases n with
    | zero => omega
    | succ n => exact (eq n).mp (h _ hN)
  · intro h n hn
    cases n with
    | zero => simp [Walk.ct_zero, Pressure.coeff_zero]
    | succ n => exact (eq n).mpr (h _ (by omega) hn)

theorem fits_iff (T : Blocks ℂ) (l : ℂ) {N : ℕ} (lo : 8 ≤ N) (hi : N ≤ 12) :
    Fits T l N ↔ -l * moment T 2 / 2 = 0 ∧ (moments T).Matches 1 l N := by
  rw [fits_iff_moments]
  let P (n : ℕ) := -l * moment T n = (n : ℂ) * (Pressure.coeff n : ℂ)
  have h₂ : P 2 ↔ -l * moment T 2 / 2 = 0 := by
    simp [P, Pressure.coeff_two]
  have e (n : ℕ) (z : ℂ) (h : (n : ℂ) * (Pressure.coeff n : ℂ) = 12*z) :
      P n ↔ -l * (moment T n / 12) = z := by
    unfold P
    rw [h, ← mul_div_assoc, div_eq_iff (by norm_num : (12:ℂ) ≠ 0), mul_comm z]
  have h₄ := e 4 1 (by norm_num [Pressure.coeff_four])
  have h₆ := e 6 11 (by norm_num [Pressure.coeff_six])
  have h₈ := e 8 125 (by norm_num [Pressure.coeff_eight])
  have h₁₀ := e 10 1650 (by norm_num [Pressure.coeff_ten])
  have h₁₂ := e 12 24044 (by norm_num [Pressure.coeff_twelve])
  simp only [Chart.Matches, moments, samples, one_pow, mul_one, ← h₂, ← h₄, ← h₆, ← h₈,
    ← h₁₀, ← h₁₂]
  constructor
  · intro h
    exact ⟨h _ (by decide) (by omega), h _ (by decide) (by omega), h _ (by decide) (by omega),
      h _ (by decide) (by omega), h _ (by decide), h _ (by decide)⟩
  · rintro ⟨h2,h4,h6,h8,h10,h12⟩ n hn hN
    by_cases ho : n % 2 = 1
    · have hz : Pressure.coeff n = 0 := by
        convert Pressure.coeff_odd (n/2) using 2
        omega
      rw [Unit.moment_odd T n ho, hz]
      simp
    have : n = 2 ∨ n = 4 ∨ n = 6 ∨ n = 8 ∨ n = 10 ∨ n = 12 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    · exact h2
    · exact h4
    · exact h6
    · exact h8
    · exact h10 hN
    · exact h12 hN

theorem Fits.reduce {a b c d e l : ℂ} {N : ℕ} (hf : Fits (full a b c d e) l N)
    (lo : 8 ≤ N) (hi : N ≤ 12) :
    d = 0 ∧ ∃ b' c', (Chart.traces a b' c').Matches 1 l N := by
  obtain ⟨h₂,h⟩ := (fits_iff _ _ lo hi).mp hf
  have hl : l ≠ 0 := by
    intro he
    have h₄ := h.1
    simp [he] at h₄
  obtain ⟨hd, b', c', h'⟩ := full_reduction a b c d e l hl h₂
  exact ⟨hd, b', c', h' ▸ h⟩

theorem fits_reduced (a b c l : ℂ) {N : ℕ} (lo : 8 ≤ N) (hi : N ≤ 12) :
    Fits (full a b c 0 0) l N ↔ (Chart.traces a b c).Matches 1 l N := by
  have h₂ : moment (full a b c 0 0) 2 = 0 := by
    rw [Gauge.moment_two _ 0 (by simp [full])]
    norm_num
  rw [fits_iff _ _ lo hi, reduced_moments, h₂, mul_zero, zero_div, eq_self, true_and]

theorem obstruction_free (hc : Chart.plane.FreeCertificate) (a b c d e l : ℂ) :
    ¬ Fits (full a b c d e) l 12 := by
  intro hf
  obtain ⟨_, b', c', h⟩ := hf.reduce (by decide) le_rfl
  exact Chart.no_match_through_twelve hc a b' c' l h

theorem obstruction_quarter (hc : Chart.plane.QuarterCertificate) (a b c d e : ℂ) :
    ¬ Fits (full a b c d e) (1/4) 10 := by
  intro hf
  obtain ⟨_, b', c', h⟩ := hf.reduce (by decide) (by decide)
  exact Chart.no_quarter_match_through_ten hc a b' c' h

/-- Unconditional restriction on the three-weight family. In particular
the lines c = ±b already fail by order ten for every multiplier. -/
theorem necessary_turn_weights {a b c l : ℂ} {N : ℕ}
    (hf : Fits (full a b c 0 0) l N) (lo : 8 ≤ N) (hi : N ≤ 12)
    (h : 10 ≤ N ∨ l = 1/4) : b ≠ 0 ∧ c ≠ 0 ∧ c ≠ b ∧ c ≠ -b :=
  Chart.necessary_turn_weights ((fits_reduced _ _ _ _ lo hi).mp hf) h

def canonical := full 1 Chart.canonicalWeight Chart.canonicalWeight 0 0

private theorem canonical_moments :
    moment canonical 4 = -48 ∧ moment canonical 6 = -528 ∧
    moment canonical 8 = 12 * (-180 - 128 * (Real.sqrt 2 : ℂ)) := by
  obtain ⟨h4,h6,h8⟩ := Chart.canonical_traces
  rw [← reduced_moments] at h4 h6 h8
  change moment canonical 4 / 12 = -4 at h4
  change moment canonical 6 / 12 = -44 at h6
  change moment canonical 8 / 12 = _ at h8
  exact ⟨by linear_combination 12 * h4, by linear_combination 12 * h6,
    by linear_combination 12 * h8⟩

/-- The canonical plus-sign spin transport agrees with every term through
degree seven. Its first failure is at degree eight. -/
theorem canonical_first_failure :
    Fits canonical (1/4) 7 ∧
    PowerSeries.coeff 8 ((1/4 : ℂ) • ctLogDet canonical) =
      135/2 + 48 * (Real.sqrt 2 : ℂ) ∧
    ¬ Fits canonical (1/4) 8 := by
  obtain ⟨h4,h6,h8⟩ := canonical_moments
  have he : PowerSeries.coeff 8 ((1/4 : ℂ) • ctLogDet canonical) =
      135/2 + 48 * (Real.sqrt 2 : ℂ) := by
    have h := Walk.ct_mul canonical 7
    rw [h8] at h
    rw [PowerSeries.coeff_smul, smul_eq_mul]
    norm_num at h
    linear_combination h / 32
  refine ⟨?_, he, ?_⟩
  · rw [fits_iff_moments]
    intro n hn hN
    by_cases ho : n % 2 = 1
    · have hz : Pressure.coeff n = 0 := by
        convert Pressure.coeff_odd (n/2) using 2
        omega
      rw [Unit.moment_odd canonical n ho, hz]
      simp
    have : n = 2 ∨ n = 4 ∨ n = 6 := by omega
    rcases this with rfl | rfl | rfl
    · rw [Gauge.moment_two _ 0 (by simp [canonical, full]), Pressure.coeff_two]
      norm_num
    · rw [h4, Pressure.coeff_four]
      norm_num
    · rw [h6, Pressure.coeff_six]
      norm_num
  · intro hf
    have h := hf 8 le_rfl
    rw [he, Pressure.coeff_eight] at h
    exact Chart.canonical_eighth_ne (by simpa using h)

/-- Existence with free multiplier through order eleven, obtained by lifting
a smooth point modulo thirteen. -/
theorem exists_free_fit : ∃ a b c l : ℂ, Fits (full a b c 0 0) l 11 := by
  obtain ⟨a,b,c,l,h⟩ := Smooth.exists_free
  refine ⟨a,b,c,l,(fits_reduced _ _ _ _ (by decide) (by decide)).mpr ?_⟩
  norm_num [Chart.Matches] at h ⊢
  exact h

/-- Existence at the prescribed multiplier through order nine, obtained by
lifting a smooth point modulo seventeen. -/
theorem exists_quarter_fit : ∃ a b c : ℂ, Fits (full a b c 0 0) (1/4) 9 := by
  obtain ⟨a,b,c,h⟩ := Smooth.exists_quarter
  refine ⟨a,b,c,(fits_reduced _ _ _ _ (by decide) (by decide)).mpr ?_⟩
  norm_num [Chart.Matches] at h ⊢
  exact h

/-- The residual-resultant hypotheses count distinct ratios among the
actual log-determinants. The odd order after the last even fit is included. -/
theorem seventy_two_ratios {r : Polynomial ℂ} (hr : Chart.Residual Chart.plane.G10 12 72 r) :
    ∃ s : Finset ℂ, s.card = 72 ∧ ∀ y, y ∈ s ↔
      ∃ l a b c : ℂ, b ≠ 0 ∧ c/b = y ∧ Fits (full a b c 0 0) l 11 := by
  obtain ⟨s,hs,h⟩ := Chart.seventy_two_ratios hr
  refine ⟨s,hs,fun y => ?_⟩
  rw [h]
  simp only [Chart.Realizes, fits_reduced _ _ _ _ (N := 11) (by decide) (by decide)]
  norm_num [Chart.Matches]

theorem forty_eight_ratios {r : Polynomial ℂ} (hr : Chart.Residual Chart.plane.U 8 48 r) :
    ∃ s : Finset ℂ, s.card = 48 ∧ ∀ y, y ∈ s ↔
      ∃ a b c : ℂ, b ≠ 0 ∧ c/b = y ∧ Fits (full a b c 0 0) (1/4) 9 := by
  obtain ⟨s,hs,h⟩ := Chart.forty_eight_ratios hr
  refine ⟨s,hs,fun y => ?_⟩
  rw [h]
  simp only [Chart.Realizes, fits_reduced _ _ _ _ (N := 9) (by decide) (by decide)]
  norm_num [Chart.Matches]

end Turns.Reciprocal
