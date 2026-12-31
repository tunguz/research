import Turns.ReciprocalCharts
import Turns.LiftSpecialization

/-!
# Existence at the last surviving even orders

The free system (G₈,G₁₀) has a smooth solution at (4,4) modulo 13.
The fixed-multiplier system (G₈,U) has one at (3,13) modulo 17.
Both residues avoid h₄h₆ = 0. Lift the two equations simultaneously,
then specialize the integral polynomial system to ℂ keeping h₄h₆
nonzero. This proves the two existence claims without any resultant
factorization or count of surviving turn ratios.
-/

noncomputable section
namespace Turns.Reciprocal.Smooth

open MvPolynomial

abbrev P := MvPolynomial (Fin 2) ℤ

def normalized : Chart P := Chart.traces (MvPolynomial.X 0) 1 (MvPolynomial.X 1)
def good := normalized.h4 * normalized.h6

def system (g : P) : Fin 2 → P := ![normalized.G8,g]

theorem transfer {p : ℕ} [Fact p.Prime] (g : P) (z : Fin 2 → ZMod p)
    (h₁ : aeval z normalized.G8 = 0) (h₂ : aeval z g = 0)
    (hgood : aeval z good ≠ 0)
    (hdet : aeval z (pderiv 0 normalized.G8) * aeval z (pderiv 1 g)
      - aeval z (pderiv 1 normalized.G8) * aeval z (pderiv 0 g) ≠ 0) :
    ∃ x : Fin 2 → ℂ, aeval x normalized.G8 = 0 ∧ aeval x g = 0 ∧ aeval x good ≠ 0 := by
  have hF : ∀ i, aeval z (system g i) = 0 := by
    intro i
    fin_cases i
    · exact h₁
    · exact h₂
  have hJ : aeval z (Lift.minor (system g) id) ≠ 0 := by
    rw [Lift.aeval_minor, Matrix.det_fin_two]
    exact hdet
  obtain ⟨y, hy, _, he, _⟩ := Lift.exists_lift _ _ z hF hJ
  obtain ⟨x, hx, hx'⟩ := Specialization.exists_complex_of_int_nonzero
    (system g) good y he (Lift.isUnit_aeval hy hgood).ne_zero
  exact ⟨x, hx 0, hx 1, hx'⟩

private theorem pd_num (i : Fin 2) (n : ℕ) [n.AtLeastTwo] :
    pderiv i (OfNat.ofNat n : P) = 0 :=
  Derivation.map_natCast _ n

set_option maxHeartbeats 3000000 in
theorem free_point :
    ∃ x : Fin 2 → ℂ, aeval x normalized.G8 = 0 ∧
      aeval x normalized.G10 = 0 ∧ aeval x good ≠ 0 := by
  let _ : Fact (Nat.Prime 13) := ⟨by decide⟩
  refine transfer normalized.G10 (![4,4] : Fin 2 → ZMod 13) ?_ ?_ ?_ ?_
  all_goals
    simp [good, normalized, Chart.G8, Chart.G10, Chart.traces, map_ofNat]
    try decide +kernel
  repeat rw [pd_num]
  simp
  decide +kernel

set_option maxHeartbeats 3000000 in
theorem quarter_point :
    ∃ x : Fin 2 → ℂ, aeval x normalized.G8 = 0 ∧
      aeval x normalized.U = 0 ∧ aeval x good ≠ 0 := by
  let _ : Fact (Nat.Prime 17) := ⟨by decide⟩
  refine transfer normalized.U (![3,13] : Fin 2 → ZMod 17) ?_ ?_ ?_ ?_
  all_goals
    simp [good, normalized, Chart.G8, Chart.U, Chart.traces, map_ofNat]
    try decide +kernel
  repeat rw [pd_num]
  simp
  decide +kernel

theorem extracted (x : Fin 2 → ℂ) (hg : aeval x good ≠ 0)
    (h8 : aeval x normalized.G8 = 0) :
    (Chart.traces (x 0) 1 (x 1)).h4 ≠ 0 ∧ (Chart.traces (x 0) 1 (x 1)).h6 ≠ 0 ∧
      (Chart.traces (x 0) 1 (x 1)).G8 = 0 := by
  rw [good, map_mul] at hg
  obtain ⟨h₄,h₆⟩ := mul_ne_zero_iff.mp hg
  simpa [normalized, Chart.traces, Chart.G8, map_ofNat] using And.intro h₄ (And.intro h₆ h8)

theorem exists_free :
    ∃ a b c l : ℂ, (Chart.traces a b c).Matches 1 l 10 := by
  obtain ⟨x,h8,h10,hg⟩ := free_point
  obtain ⟨hp,hq,h8'⟩ := extracted x hg h8
  have h : (Chart.traces (x 0) 1 (x 1)).Reduced 10 := by
    refine ⟨hp,hq,h8',fun _ => ?_,fun he => by omega⟩
    simpa [normalized, Chart.traces, Chart.G10, map_ofNat] using h10
  obtain ⟨ρ,l,hm⟩ := Chart.exists_match_iff.mpr h
  rw [← Chart.scale_matches, ← Chart.traces_scale] at hm
  exact ⟨_,_,_,_,hm⟩

theorem exists_quarter :
    ∃ a b c : ℂ, (Chart.traces a b c).Matches 1 (1/4) 8 := by
  obtain ⟨x,h8,hU,hg⟩ := quarter_point
  obtain ⟨hp,hq,h8'⟩ := extracted x hg h8
  have h : (Chart.traces (x 0) 1 (x 1)).Reduced 8 :=
    ⟨hp,hq,h8',fun he => by omega,fun he => by omega⟩
  have hu : (Chart.traces (x 0) 1 (x 1)).U = 0 := by
    simpa [normalized, Chart.traces, Chart.U, map_ofNat] using hU
  obtain ⟨ρ,hm⟩ := Chart.exists_quarter_match_iff.mpr ⟨h,hu⟩
  rw [← Chart.scale_matches, ← Chart.traces_scale] at hm
  exact ⟨_,_,_,hm⟩

end Turns.Reciprocal.Smooth
