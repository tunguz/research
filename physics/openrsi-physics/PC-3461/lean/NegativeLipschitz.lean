import Comparison

/- Bounds along two positive profiles, using differences rather than an
assumption that the two profiles are uniformly separated. -/
open Set
set_option autoImplicit false
noncomputable section
namespace PC3461.NegativeLipschitz

private theorem combine {a b C : ℝ} (x y : ℝ) (ha : |a| ≤ C) (hb : |b| ≤ C) :
    |a*x + b*y| ≤ C*(|x| + |y|) := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right ha (abs_nonneg x))
    (mul_le_mul_of_nonneg_right hb (abs_nonneg y))

/-- A single positive constant controls both logarithmic sources on the
full interval including its endpoints. No derivatives are needed. -/
theorem bound {a b : ℝ} {G P g p : ℝ → ℝ} (Λ c K : ℝ)
    (hG : ContinuousOn G (Icc a b)) (hP : ContinuousOn P (Icc a b))
    (hg : ContinuousOn g (Icc a b)) (hp : ContinuousOn p (Icc a b))
    (pG : ∀ x ∈ Icc a b, 0 < G x) (pP : ∀ x ∈ Icc a b, 0 < P x)
    (pg : ∀ x ∈ Icc a b, 0 < g x) (pp : ∀ x ∈ Icc a b, 0 < p x) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Icc a b,
      |(P x/G x - 2*c - 2*Λ*G x) - (p x/g x - 2*c - 2*Λ*g x)| ≤
        C*(|G x - g x| + |P x - p x|) ∧
      |(K/(G x*P x^2) - P x/G x - 2*Λ*G x) - (K/(g x*p x^2) - p x/g x - 2*Λ*g x)| ≤
        C*(|G x - g x| + |P x - p x|) := by
  let I := Icc a b
  let W := fun x => p x/(G x*g x)
  let A := fun x => -W x - 2*Λ
  let B := fun x => 1/G x
  let D := fun x => -K/(G x*g x*P x^2) + W x - 2*Λ
  let E := fun x => -K*(P x+p x)/(g x*P x^2*p x^2) - B x
  have hW : ContinuousOn W I :=
    hp.div (hG.mul hg) (fun x hx => (mul_pos (pG x hx) (pg x hx)).ne')
  have hA : ContinuousOn A I := hW.neg.sub continuousOn_const
  have hB : ContinuousOn B I := continuousOn_const.div hG (fun x hx => (pG x hx).ne')
  have hD : ContinuousOn D I := by
    refine ((continuousOn_const.div ((hG.mul hg).mul (hP.pow 2)) ?_).add hW).sub continuousOn_const
    exact fun x hx => (mul_pos (mul_pos (pG x hx) (pg x hx)) (pow_pos (pP x hx) 2)).ne'
  have hE : ContinuousOn E I := by
    refine ((continuousOn_const.mul (hP.add hp)).div
      ((hg.mul (hP.pow 2)).mul (hp.pow 2)) ?_).sub hB
    exact fun x hx => (mul_pos (mul_pos (pg x hx) (pow_pos (pP x hx) 2))
      (pow_pos (pp x hx) 2)).ne'
  let M := fun x => |A x| + |B x| + |D x| + |E x|
  have hm : ContinuousOn M I := ((hA.abs.add hB.abs).add hD.abs).add hE.abs
  obtain ⟨C, upper⟩ := isCompact_Icc.bddAbove_image hm
  refine ⟨|C| + 1, by positivity, ?_⟩
  intro x hx
  have hmx : |A x| + |B x| + |D x| + |E x| ≤ |C|+1 :=
    (show M x ≤ C from upper ⟨x,hx,rfl⟩).trans (by linarith [le_abs_self C])
  have nG := (pG x hx).ne'
  have nP := (pP x hx).ne'
  have ng := (pg x hx).ne'
  have np := (pp x hx).ne'
  have a0 := abs_nonneg (A x)
  have b0 := abs_nonneg (B x)
  have d0 := abs_nonneg (D x)
  have e0 := abs_nonneg (E x)
  constructor
  · have eq : (P x/G x - 2*c - 2*Λ*G x) - (p x/g x - 2*c - 2*Λ*g x) =
        A x*(G x-g x) + B x*(P x-p x) := by
      dsimp [A, W, B]
      field_simp
      ring
    rw [eq]
    exact combine _ _ (by linarith) (by linarith)
  · have eq : (K/(G x*P x^2) - P x/G x - 2*Λ*G x) - (K/(g x*p x^2) - p x/g x - 2*Λ*g x) =
        D x*(G x-g x) + E x*(P x-p x) := by
      dsimp [D, E, W, B]
      field_simp
      ring
    rw [eq]
    exact combine _ _ (by linarith) (by linarith)

#print axioms bound
end PC3461.NegativeLipschitz
end
