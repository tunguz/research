import Magnetization.CertificateIntervals
import Magnetization.CertificateBounds
import Magnetization.CertificateInner

/-!
# Section 5. Bounds on the five horizontal lines

Here `z` is the real parameter `z_*` of the manuscript. The function
`horizontal` is the harmonic majorant in those coordinates. The two
polynomial tests are only used on the annulus. All operations with variable
denominators use the strict inner radius bound.
-/

noncomputable section

namespace Magnetization.Certificate

open Real

def g (k : ℕ) (r : ℝ) :=
  (17/100)^k * (1-r^k) / (r^k * (1-(17/100)^k))

def correction (b z : ℝ) :=
  let r := radius b z
  let a := imag b z
  a * (11/100 + (15/4)*g 1 r + (67/80)*g 3 r*(3*r-4*a^2))

def V (b z : ℝ) := upperTerm b z - correction b z

def horizontal (b z : ℝ) :=
  (21/5) * arsinh (b*z) - (11/40)*(2*z^2-1)*(b*z)*√(1+(b*z)^2) - correction b z +
    2 * Inner.F / π * arctan (2 * √Inner.R * imag b z / (radius b z - Inner.R))

/-- The cleared polynomial evaluated at a point of the annulus. -/
theorem gap_eq {b z : ℝ} (hr : 0 < radius b z) (H : ℝ) :
    gap b H z = (H - V b z) * (radius b z)^3 := by
  have h₁ : (radius b z)^3 * g 1 (radius b z) =
      (17/100)*(radius b z)^2*(1-radius b z)/(1-17/100) := by
    unfold g
    simp only [pow_one]
    field_simp
  have h₃ : (radius b z)^3 * g 3 (radius b z) =
      (17/100)^3*(1-(radius b z)^3)/(1-(17/100)^3) := by
    unfold g
    field_simp
  unfold gap V correction
  dsimp only
  rw [← h₁, ← h₃]
  ring

/-- The majorant on the part of a horizontal line outside the inner disk. -/
def LineBound (b H : ℝ) : Prop :=
  ∀ z ∈ Set.Icc (0 : ℝ) 1, Inner.R < radius b z → horizontal b z < H

private lemma apply_tests {b H z : ℝ} (hb : 0 ≤ b) (hz : z ∈ Set.Icc (0 : ℝ) 1)
    (hr : Inner.R < radius b z) (ht : 0 < testA b H z ∨ 0 < testB b H z) :
    horizontal b z < H := by
  have hp : 17/100 < radius b z := by norm_num [Inner.R] at hr ⊢; exact hr
  have hr₀ : 0 < radius b z := by linarith
  have hterm : (21/5) * arsinh (b*z) - (11/40)*(2*z^2-1)*(b*z)*√(1+(b*z)^2) ≤
      upperTerm b z := by
    have hs : 2*z^2-1 ≤ 1 := by nlinarith [hz.1, hz.2]
    have ht' := horizontal_term_upper (mul_nonneg hb hz.1) hs
    unfold upperTerm
    dsimp only
    simpa only [mul_pow] using ht'
  have him : 0 ≤ imag b z := mul_nonneg hb (sq_nonneg _)
  have harg := Inner.arc_upper_inside him hr
  have harg' : 2 * Inner.F / π * arctan (2 * √Inner.R * imag b z / (radius b z - Inner.R)) ≤
      min (47/200) ((247/2000)*imag b z / (radius b z - 17/100)) := by
    norm_num [Inner.F, Inner.R] at harg ⊢
    exact harg
  unfold horizontal
  apply lt_of_le_of_lt (add_le_add (sub_le_sub hterm (le_refl (correction b z))) harg')
  change V b z + _ < H
  have hr₃ : 0 < (radius b z)^3 := by positivity
  rcases ht with h | h
  · rw [testA, gap_eq hr₀] at h
    have he : (247/2000)*imag b z < (H - V b z) * (radius b z - 17/100) := by
      apply lt_of_mul_lt_mul_right _ hr₃.le
      linarith only [h]
    have hdiv := (div_lt_iff₀ (sub_pos.mpr hp)).mpr he
    exact add_lt_of_lt_sub_left ((min_le_right _ _).trans_lt hdiv)
  · rw [testB, gap_eq hr₀] at h
    have he : (47/200 : ℝ) < H - V b z := by
      apply lt_of_mul_lt_mul_right _ hr₃.le
      exact sub_pos.mp h
    exact add_lt_of_lt_sub_left ((min_le_left _ _).trans_lt he)

/-- Outside the second test's printed endpoint, the line already lies
inside the inner disk. -/
private lemma combine {b H m e : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1) (he : 0 ≤ e)
    (hcover : e = 1 ∨ radius b e ≤ 17/100)
    (ha : ∀ {z}, 0 ≤ z → z ≤ m → 0 < testA b H z)
    (hc : m = e ∨ ∀ {z}, m ≤ z → z ≤ e → 0 < testB b H z) :
    LineBound b H := by
  intro z hz hr
  apply apply_tests hb.1 hz hr
  have hze : z ≤ e := by
    rcases hcover with rfl | h
    · exact hz.2
    by_contra! hlt
    have hsq := pow_le_pow_left₀ he hlt.le 2
    have hr' : radius b z ≤ radius b e := by
      unfold radius
      gcongr
      nlinarith [hb.1, hb.2]
    have hp : 17/100 < radius b z := by norm_num [Inner.R] at hr ⊢; exact hr
    exact (not_lt_of_ge (hr'.trans h)) hp
  rcases le_or_gt z m with hm | hm
  · exact Or.inl (ha hz.1 hm)
  · rcases hc with rfl | hc
    · exact (not_lt_of_ge hze hm).elim
    · exact Or.inr (hc hm.le hze)

/-- The five lines, with the numerical parameters of the interpolation table. -/
theorem five_lines :
    LineBound 0.20 0.5525 ∧ LineBound 0.35 0.987 ∧ LineBound 0.50 1.457 ∧
    LineBound 0.65 1.987 ∧ LineBound 0.80 2.610 := by
  norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact combine (m := 883/1000) (e := 93/100) (by norm_num [Set.mem_Icc]) (by norm_num)
      (.inr (by norm_num [radius])) line1A (.inr line1B)
  · exact combine (m := 177/200) (e := 973/1000) (by norm_num [Set.mem_Icc]) (by norm_num)
      (.inr (by norm_num [radius])) line2A (.inr line2B)
  · exact combine (m := 91/100) (e := 1) (by norm_num [Set.mem_Icc]) (by norm_num)
      (.inl rfl) line3A (.inr line3B)
  · exact combine (m := 1) (e := 1) (by norm_num [Set.mem_Icc]) (by norm_num)
      (.inl rfl) line4A (.inl rfl)
  · exact combine (m := 1) (e := 1) (by norm_num [Set.mem_Icc]) (by norm_num)
      (.inl rfl) line5A (.inl rfl)

end Magnetization.Certificate
