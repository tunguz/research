import PositiveProfiles

/- Sufficiency on the open interval. The logarithmic slope v can be
   singular at a single-rotation endpoint. Its energy flux is nevertheless
   identically zero, including at both endpoints. -/
open Set
set_option autoImplicit false
noncomputable section
namespace PC3461.PositiveFlow
open OrbitFlow PositiveProfiles

local notation "J" => Ioo (-1 : ℝ) 1

private theorem second_slope {Λ t k G P Q R u v : ℝ} (hq : Q ≠ 0)
    (hu : -u^2 = U Λ t G P Q R u)
    (he : energy Λ t k G P Q R u v = 0) :
    -(u+v)*v + u^2 = V Λ k G P Q R v := by
  unfold energy at he
  unfold U at hu
  unfold V
  rw [eq_div_iff hq] at hu ⊢
  linarith

set_option maxHeartbeats 4000000 in
/-- Every admissible normalized profile with the required twist solves
    the first-order vacuum equations, including the zero-twist case. -/
theorem flow {Λ s t k : ℝ} {om : ℝ → ℝ}
    (hl : 0 < Λ) (hs : 0 ≤ s) (hs1 : s < 1) (ht : Λ*s ≤ t+Λ) (hns : 0 < t+Λ)
    (hk : k^2 = 8*(1-s^2)*(t+2*Λ)*((t+Λ)^2-Λ^2*s^2))
    (ho : ∀ x ∈ J, HasDerivAt om (k/((1+s*x)*(angular Λ t 1 s x)^2)) x) :
    ∃ R u v : ℝ → ℝ, InteriorFlow Λ t k (-1) 1 (fun x => 1+s*x)
      (angular Λ t 1 s) (fun x => (1-x^2)*(t+3*Λ+Λ*s*x)) R u v om := by
  let G := fun x => 1+s*x
  let P := angular Λ t 1 s
  let Q := fun x => (1-x^2)*(t+3*Λ+Λ*s*x)
  let R := fun x => Λ*s - (2*(t+3*Λ)*x + 3*Λ*s*x^2)
  let u := fun x => s/G x
  let v := fun x => 2*t*s/P x - u x
  have hs' : |s| < 1 := by rwa [abs_of_nonneg hs]
  obtain ⟨pg, pq, pp, _⟩ := admissible (c := t) hl hs'
    (by simpa using hns) (by simpa [abs_of_nonneg hs] using ht)
  simp only [mul_one] at pq
  have g0 (x : ℝ) (hx : x ∈ J) : G x ≠ 0 := (pg _ (Ioo_subset_Icc_self hx)).ne'
  have p0 (x : ℝ) (hx : x ∈ J) : P x ≠ 0 := (pp x hx).ne'
  have q0 (x : ℝ) (hx : x ∈ J) : Q x ≠ 0 := (pq x hx).ne'
  have dg (x : ℝ) : HasDerivAt G s x :=
    (((hasDerivAt_id' x).const_mul s).const_add 1).congr_deriv (mul_one s)
  have dp (x : ℝ) (hx : x ∈ J) : HasDerivAt P (P x * v x) x := by
    have h₁ := g0 x hx
    have h₂ := p0 x hx
    have dn := (((dg x).fun_pow 2).const_mul t).add_const ((t+2*Λ*1)*(1^2-s^2))
    refine (dn.fun_div (dg x) h₁).congr_deriv ?_
    dsimp only [v,u]
    field_simp
    unfold P angular G
    unfold G at h₁
    norm_num
    field_simp
  have du (x : ℝ) (hx : x ∈ J) : HasDerivAt u (-(u x)^2) x := by
    have h₁ := g0 x hx
    refine ((hasDerivAt_const x s).fun_div (dg x) h₁).congr_deriv ?_
    unfold u
    field_simp
    ring
  have hu (x : ℝ) (hx : x ∈ J) : -(u x)^2 = U Λ t (G x) (P x) (Q x) (R x) (u x) := by
    have h₁ := g0 x hx
    unfold U u
    rw [eq_div_iff (q0 x hx)]
    field_simp
    unfold P angular
    unfold G at h₁
    unfold G R Q
    field_simp
    ring
  have he (x : ℝ) (hx : x ∈ J) :
      energy Λ t k (G x) (P x) (Q x) (R x) (u x) (v x) = 0 := by
    have h₁ := g0 x hx
    have h₂ := p0 x hx
    unfold energy v u
    field_simp
    unfold P angular G R Q
    unfold G at h₁
    rw [hk]
    field_simp
    ring
  refine ⟨R,u,v,fun x hx => pg x (Ioo_subset_Icc_self hx),pp,pq,by norm_num,
    ?_,?_,dp,?_,?_,fun x hx => (du x hx).congr_deriv (hu x hx),?_,ho⟩
  · refine (show ContinuousOn (fun _ : ℝ => (0 : ℝ)) (Icc (-1) 1) from continuousOn_const).congr ?_
    intro x hx
    change Q x * energy Λ t k (G x) (P x) (Q x) (R x) (u x) (v x) = 0
    rcases hx.1.eq_or_lt with ha|ha
    · norm_num [Q, ← ha]
    rcases hx.2.eq_or_lt with hb|hb
    · norm_num [Q, hb]
    rw [he x ⟨ha,hb⟩, mul_zero]
  · intro x hx
    refine (dg x).congr_deriv ?_
    change s = G x * (s/G x)
    have hg := g0 x hx
    field_simp
  · intro x _
    have hx := hasDerivAt_id' x
    refine (((hx.fun_pow 2).const_sub 1).fun_mul
      ((hx.const_mul (Λ*s)).const_add (t+3*Λ))).congr_deriv ?_
    unfold R
    norm_num
    ring
  · intro x _
    have hx := hasDerivAt_id' x
    refine ((((hx.const_mul (2*(t+3*Λ))).fun_add
      ((hx.fun_pow 2).const_mul (3*Λ*s))).const_sub (Λ*s))).congr_deriv ?_
    norm_num
    ring
  · intro x hx
    have hp := p0 x hx
    refine (((hasDerivAt_const x (2*t*s)).fun_div (dp x hx) hp).fun_sub
      (du x hx)).congr_deriv ?_
    refine Eq.trans ?_ (second_slope (q0 x hx) (hu x hx) (he x hx))
    unfold v
    field_simp
    ring

#print axioms flow
end PC3461.PositiveFlow
end
