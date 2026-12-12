/- Two-point estimates for weighted averages. The weights may vanish
at either endpoint, so the relative estimates are stated without division. -/
namespace FP
local notation "I" => Icc (-1 : ℝ) 1
local notation "J" => Ioo (-1 : ℝ) 1

theorem absProd {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a*b| ≤ A*B := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

theorem diffProd {a b a' b' A B C D : ℝ}
    (ha : |a| ≤ A) (hb : |b'| ≤ B) (hc : |a-a'| ≤ C) (hd : |b-b'| ≤ D) :
    |a*b - a'*b'| ≤ A * D + C * B := by
  rw [show a*b - a'*b' = a*(b-b') + (a-a')*b' by ring]
  exact (abs_add_le _ _).trans (add_le_add (absProd ha hd) (absProd hc hb))

structure Weight (ρ : ℝ → ℝ) : Prop where
  cont : ContinuousOn ρ I
  pos : ∀ x ∈ J, 0 < ρ x

namespace Weight
variable {ρ σ f g : ℝ → ℝ} {B D L : ℝ}

private lemma mass (hr : Weight ρ) : 0 < ∫ x in (-1 : ℝ)..1, ρ x :=
  intervalIntegral.intervalIntegral_pos_of_pos_on
    (hr.cont.intervalIntegrable_of_Icc (by norm_num)) hr.pos (by norm_num)

theorem centered (hr : Weight ρ) (hf : ContinuousOn f I) :
    (∫ x in (-1 : ℝ)..1, ρ x * (f x - restoreMean ρ f)) = 0 := by
  simp_rw [mul_sub]
  rw [intervalIntegral.integral_sub (f := fun x => ρ x * f x) (g := fun x => ρ x * restoreMean ρ f)
      ((hr.cont.mul hf).intervalIntegrable_of_Icc (by norm_num))
      ((hr.cont.mul continuousOn_const).intervalIntegrable_of_Icc (by norm_num)),
      intervalIntegral.integral_mul_const, restoreMean, mul_div_cancel₀ _ hr.mass.ne', sub_self]

private lemma integralBound (hr : Weight ρ) (hf : ContinuousOn f I)
    (hb : ∀ x ∈ J, |f x| ≤ ρ x * B) :
    |∫ x in (-1 : ℝ)..1, f x| ≤ (∫ x in (-1 : ℝ)..1, ρ x) * B := by
  rw [← intervalIntegral.integral_mul_const]
  exact (intervalIntegral.abs_integral_le_integral_abs (by norm_num : (-1 : ℝ) ≤ 1)).trans
    (intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num)
      (hf.abs.intervalIntegrable_of_Icc (by norm_num))
      ((hr.cont.mul continuousOn_const).intervalIntegrable_of_Icc (by norm_num)) hb)

theorem bound (hr : Weight ρ) (hf : ContinuousOn f I) (hb : ∀ x ∈ I, |f x| ≤ B) :
    |restoreMean ρ f| ≤ B := by
  rw [restoreMean, abs_div, abs_of_pos hr.mass, div_le_iff₀ hr.mass, mul_comm B]
  apply hr.integralBound (hr.cont.mul hf)
  intro x hx
  simp only [Pi.mul_apply, abs_mul, abs_of_pos (hr.pos x hx)]
  exact mul_le_mul_of_nonneg_left (hb x (Ioo_subset_Icc_self hx)) (hr.pos x hx).le

theorem changeBound (hr : Weight ρ) (hs : Weight σ)
    (hf : ContinuousOn f I) (hg : ContinuousOn g I)
    (hb : ∀ x ∈ I, |g x| ≤ B) (hd : ∀ x ∈ I, |f x - g x| ≤ D)
    (hl : ∀ x ∈ I, |ρ x - σ x| ≤ ρ x * L) :
    |restoreMean ρ f - restoreMean σ g| ≤ D + L*(2*B) := by
  let m := restoreMean σ g
  have hm : |m| ≤ B := hs.bound hg hb
  let F := fun x => ρ x * (f x - m) - σ x * (g x - m)
  have c₁ : ContinuousOn (fun x => ρ x * (f x - m)) I :=
    hr.cont.mul (hf.sub continuousOn_const)
  have c₂ : ContinuousOn (fun x => σ x * (g x - m)) I :=
    hs.cont.mul (hg.sub continuousOn_const)
  have hbF (x : ℝ) (hx : x ∈ J) : |F x| ≤ ρ x * (D + L*(2*B)) := by
    have hc := Ioo_subset_Icc_self hx
    have hgm : |g x - m| ≤ 2*B := by
      exact (abs_sub _ _).trans (by linarith [hb x hc])
    have hfg : |(f x - m) - (g x - m)| ≤ D := by simpa using hd x hc
    calc
      _ ≤ ρ x * D + ρ x * L * (2*B) :=
        diffProd (abs_of_pos (hr.pos _ hx)).le hgm (hl x hc) hfg
      _ = _ := by ring
  have he : (∫ x in (-1 : ℝ)..1, F x) =
      (∫ x in (-1 : ℝ)..1, ρ x) * (restoreMean ρ f - restoreMean σ g) := by
    dsimp only [F, m]
    rw [intervalIntegral.integral_sub (c₁.intervalIntegrable_of_Icc (by norm_num))
          (c₂.intervalIntegrable_of_Icc (by norm_num)),
        hs.centered hg, sub_zero]
    simp_rw [mul_sub]
    rw [intervalIntegral.integral_sub (f := fun x => ρ x * f x) (g := fun x => ρ x * m)
          ((hr.cont.mul hf).intervalIntegrable_of_Icc (by norm_num))
          ((hr.cont.mul continuousOn_const).intervalIntegrable_of_Icc (by norm_num)),
        intervalIntegral.integral_mul_const, restoreMean, mul_div_cancel₀ _ hr.mass.ne']
  have hh := hr.integralBound (f := F) (c₁.sub c₂) hbF
  rw [he, abs_mul, abs_of_pos hr.mass] at hh
  exact le_of_mul_le_mul_left hh hr.mass

end Weight
end FP
