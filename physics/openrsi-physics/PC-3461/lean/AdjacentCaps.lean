import Mathlib.Tactic.IntervalCases
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/- Adjacency of certified angular intervals at l = n + 3, for l ≥ 10. -/
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
noncomputable section
namespace PC3461.Projection.Adjacent

def D (x : ℝ) := 3*x*(x+1)-8
def coeff (z : ℝ) := (z-10)^3*(z+5)^2*(z+20)
def P (x : ℝ) := coeff (D x) * D (x+1)^6
def Q (x : ℝ) := coeff (D (x+1)) * D x^6

private theorem lower {x : ℝ} (hx : 10 ≤ x) (hu : x ≤ 1500000) :
    0 < 1000*D (x+1)^2*((Q x-P x)*x^9-225*Q x) - x^9*Q x := by
  let t := x-10
  have ht : 0 ≤ t := by unfold t; linarith
  have hs : 0 ≤ 1499990-t := by unfold t; linarith
  have clear (y : ℝ) (hy : 0 ≤ y) :
      0 < 1000*D (y+10+1)^2*((Q (y+10)-P (y+10))*(y+10)^9-225*Q (y+10))
        - (y+10)^9*Q (y+10) -
        (1499990-y)*(531441*y^32+182815704*y^31) := by
    unfold P Q coeff D
    ring_nf
    positivity
  have h := lt_of_sub_pos (clear t ht)
  rw [show t+10=x by unfold t; ring] at h
  exact lt_of_le_of_lt (mul_nonneg hs (by positivity)) h

private theorem upper {x : ℝ} (hx : 1500001 ≤ x) :
    0 < P x - 1000 * D (x+1)^2 * (Q x - P x) := by
  have clear (y : ℝ) (hy : 0 ≤ y) :
      0 < P (y+1500001) - 1000 * D (y+1500001+1)^2 *
        (Q (y+1500001) - P (y+1500001)) := by
    unfold P Q coeff D
    ring_nf
    positivity
  simpa using clear (x-1500001) (sub_nonneg.mpr hx)

def b (x : ℝ) := 10 / D x
def m (x : ℝ) := (1-b x)/3
def seed (x : ℝ) := 8*(m x)^3*(1-m x)^2*(1-2*m x)
def cutoff (x : ℝ) := seed x * Real.exp (-(b x)^2/100000)

private theorem dlarge {x : ℝ} (hx : 10 ≤ x) : 10 < D x := by
  unfold D
  nlinarith

private theorem common {x : ℝ} (hx : 10 ≤ x) :
    ∃ c : ℝ, 0 < c ∧ c * seed x = P x ∧ c * seed (x+1) = Q x ∧
        0 < P x ∧ 0 < Q x := by
  have hd := dlarge hx
  have he := dlarge (x := x+1) (by linarith)
  have hd' : 0 < D x := by linarith
  have he' : 0 < D (x+1) := by linarith
  have hd'' : 0 < D x - 10 := by linarith
  have he'' : 0 < D (x+1) - 10 := by linarith
  refine ⟨729/32 * D x^6 * D (x+1)^6, by positivity, ?_, ?_, ?_, ?_⟩
  · unfold seed m b P coeff
    field_simp
    ring
  · unfold seed m b Q coeff
    field_simp
    ring
  · unfold P coeff
    positivity
  · unfold Q coeff
    positivity

/-- The entire previous peak enclosure is below the new lower endpoint. -/
theorem apart {x : ℝ} (hx : 10 ≤ x) (hu : x ≤ 1500000) :
    seed x * Real.exp (225/x^9) < cutoff (x+1) := by
  obtain ⟨c,hc,hp,hq,_,hq'⟩ := common hx
  have he : 0 < D (x+1) := lt_trans (by norm_num) (dlarge (by linarith))
  have hx' : 0 < x := by linarith
  have bound : P x < Q x * (-(b (x+1))^2/100000 - 225/x^9 + 1) := by
    unfold b
    field_simp
    linarith only [lower hx hu]
  have h := lt_of_lt_of_le bound
    (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hq'.le)
  rw [Real.exp_sub, ← mul_div_assoc, lt_div_iff₀ (Real.exp_pos _)] at h
  unfold cutoff
  apply lt_of_mul_lt_mul_left _ hc.le
  rwa [← mul_assoc, ← mul_assoc, hp, hq]

/-- The next cutoff lies strictly below this seed at every higher order. -/
theorem meet {x : ℝ} (hx : 1500001 ≤ x) : cutoff (x+1) < seed x := by
  obtain ⟨c,hc,hp,hq,hp',_⟩ := common (x := x) (by linarith)
  have he : 0 < D (x+1) := lt_trans (by norm_num) (dlarge (by linarith))
  have bound : Q x < P x * ((b (x+1))^2/100000 + 1) := by
    unfold b
    field_simp
    linarith only [upper hx]
  have h := lt_of_lt_of_le bound
    (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hp'.le)
  unfold cutoff
  rw [neg_div,Real.exp_neg,← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
  apply lt_of_mul_lt_mul_left _ hc.le
  rwa [← mul_assoc, hp, hq]

/-- A conservative common rational endpoint suffices for the seven initial pairs. -/
theorem small (x : ℕ) (hl : 3 ≤ x) (hu : x ≤ 9) :
    seed x * Real.exp (225/(x:ℝ)^9) < seed (x+1) * (1 - 3*b (x+1)^2/500) := by
  let Y := seed (x+1) * (1 - 3*b (x+1)^2/500)
  let g := 225/(x:ℝ)^9
  have hc : 0 < Y ∧ seed x < Y * (-g + 1) := by
    dsimp only [Y, g]
    interval_cases x <;> norm_num [seed, m, b, D]
  have h := lt_of_lt_of_le hc.2
    (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hc.1.le)
  rw [Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos _)] at h
  exact h

#print axioms small
#print axioms apart
#print axioms meet
end PC3461.Projection.Adjacent
