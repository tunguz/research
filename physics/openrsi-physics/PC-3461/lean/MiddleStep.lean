import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FinCases

/- A posteriori error bounds for SHOT_EXAMPLES.md. Time is scaled to [0,1].
   The defect vanishes to order n. Only the vector field inside the proposed
   tube is required to be Lipschitz. -/
open Set Real
set_option autoImplicit false
noncomputable section
namespace PC3461.Projection.Middle

def fence (n : ℕ) (K D ε t : ℝ) : ℝ :=
  exp (K*t) * (D / (n+1) * t^(n+1) + ε*t)

theorem fence_deriv (n : ℕ) (K D ε t : ℝ) :
    HasDerivAt (fence n K D ε)
      (K * fence n K D ε t + exp (K*t) * (D * t^n + ε)) t := by
  have hp : HasDerivAt (fun x : ℝ => D / (n+1) * x^(n+1)) (D * t^n) t := by
    convert! (hasDerivAt_pow (n+1) t).const_mul (D / (n+1)) using 1
    rw [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
    have hn : 0 < (n:ℝ)+1 := by positivity
    field_simp
  have ht : HasDerivAt (fun x : ℝ => ε*x) ε t := by
    simpa using (hasDerivAt_id' t).const_mul ε
  convert! ((hasDerivAt_id' t).const_mul K).exp.fun_mul (hp.add ht) using 1
  unfold fence
  simp only [Pi.add_apply]
  ring

theorem fence_le {n : ℕ} {K D ε t : ℝ} (hK : 0 ≤ K) (hD : 0 ≤ D) (he : 0 ≤ ε)
    (ht : t ∈ Icc (0:ℝ) 1) :
    fence n K D ε t ≤ exp K * (D / (n+1) + ε) := by
  have h0 := ht.1
  have hp : t^(n+1) ≤ 1 := pow_le_one₀ h0 ht.2
  apply mul_le_mul _ _ (by positivity) (exp_pos _).le
  · exact exp_le_exp.mpr (mul_le_of_le_one_right hK ht.2)
  exact add_le_add (mul_le_of_le_one_right (by positivity) hp)
    (mul_le_of_le_one_right he ht.2)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {K D R h L b : ℝ} {n : ℕ}

/-- First-exit comparison against a power-weighted defect. This also works
on every prefix of the integration step. The bound on the derivative is
only required at points where the error is strictly below R. -/
theorem tube {f f' : ℝ → E} (hb : b ≤ 1) (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hr : exp K * D / (n+1) < R) (hf : ContinuousOn f (Icc 0 b))
    (hd : ∀ t ∈ Ico 0 b, HasDerivWithinAt f (f' t) (Ici t) t)
    (hi : f 0 = 0)
    (defect : ∀ t ∈ Ico 0 b, ‖f t‖ < R → ‖f' t‖ ≤ K * ‖f t‖ + D * t^n)
    {x : ℝ} (hx : x ∈ Icc 0 b) :
    ‖f x‖ ≤ exp K * D / (n+1) := by
  by_contra! h
  obtain ⟨w,hl,hu⟩ := exists_between (lt_min hr h)
  obtain ⟨hw,hxw⟩ := lt_min_iff.mp hu
  let ε := w / exp K - D / (n+1)
  have he : 0 < ε := by
    apply sub_pos.mpr
    rw [lt_div_iff₀ (exp_pos K), mul_comm, ← mul_div_assoc]
    exact hl
  have heq : exp K * (D / (n+1) + ε) = w := by
    unfold ε
    rw [add_sub_cancel, mul_div_cancel₀ _ (exp_pos K).ne']
  have hs (t : ℝ) (ht : t ∈ Icc 0 b) : fence n K D ε t ≤ w :=
    (fence_le hK hD he.le ⟨ht.1,ht.2.trans hb⟩).trans_eq heq
  have h0 : ‖f 0‖ ≤ fence n K D ε 0 := by simp [hi,fence]
  apply hxw.not_ge
  refine le_trans (image_norm_le_of_norm_deriv_right_lt_deriv_boundary
    hf hd h0 (fence_deriv n K D ε) ?_ hx) (hs _ hx)
  intro t ht he'
  have ht' : ‖f t‖ < R := he'.trans_lt ((hs t ⟨ht.1,ht.2.le⟩).trans_lt hw)
  refine (defect t ht ht').trans_lt ?_
  rw [he']
  apply add_lt_add_right
  have ht0 := ht.1
  apply lt_of_lt_of_le (show D * t^n < D * t^n + ε from lt_add_of_pos_right _ he)
  exact le_mul_of_one_le_left (by positivity) (one_le_exp (mul_nonneg hK ht0))

/-- A Lipschitz tube and a bound on the Taylor defect together enclose
the solution on any prefix on which the solution exists. -/
theorem step_error (F : E → E) (X P V : ℝ → E)
    (hb : b ≤ 1) (hh : 0 ≤ h) (hL : 0 ≤ L) (hD : 0 ≤ D)
    (hr : exp (h*L) * (h*D) / (n+1) < R)
    (hcX : ContinuousOn X (Icc 0 b)) (hcP : ContinuousOn P (Icc 0 b))
    (hdX : ∀ t ∈ Ico 0 b, HasDerivWithinAt X (h • F (X t)) (Ici t) t)
    (hdP : ∀ t ∈ Ico 0 b, HasDerivWithinAt P (V t) (Ici t) t)
    (hi : X 0 = P 0)
    (lip : ∀ t ∈ Ico 0 b, ∀ y, ‖y - P t‖ < R → ‖F y - F (P t)‖ ≤ L * ‖y - P t‖)
    (defect : ∀ t ∈ Ico 0 b, ‖h • F (P t) - V t‖ ≤ h * D * t^n)
    {x : ℝ} (hx : x ∈ Icc 0 b) :
    ‖X x - P x‖ ≤ exp (h*L) * (h*D) / (n+1) := by
  refine tube (f := fun t => X t - P t) (f' := fun t => h • F (X t) - V t)
    hb (mul_nonneg hh hL) (mul_nonneg hh hD) hr (hcX.sub hcP)
    (fun t ht => (hdX t ht).sub (hdP t ht)) (sub_eq_zero.mpr hi) ?_ hx
  intro t ht hy
  rw [show h • F (X t) - V t =
    h • (F (X t) - F (P t)) + (h • F (P t) - V t) by rw [smul_sub,sub_add_sub_cancel]]
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hh, mul_assoc h L]
  exact add_le_add (mul_le_mul_of_nonneg_left (lip t ht (X t) hy) hh) (defect t ht)

/-- Coordinate coefficient sums bound the sup-norm polynomial defect. -/
theorem power_defect {ι : Type} [Fintype ι] {M : ℕ} {c : ι → ℕ → ℝ}
    {g : ι → ℝ} {t : ℝ} (hD : 0 ≤ D) (ht : t ∈ Icc (0:ℝ) 1)
    (hg : ∀ i, g i = ∑ j ∈ Finset.range M, c i j * t^(n+j))
    (hc : ∀ i, ∑ j ∈ Finset.range M, |c i j| ≤ D) : ‖g‖ ≤ D*t^n := by
  have ht0 := ht.1
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ D*t^n)).mpr
  intro i
  rw [hg i]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (hc i) (by positivity : 0 ≤ t^n))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_of_nonneg ht.1,pow_add]
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (by positivity) (pow_le_one₀ ht.1 ht.2)) (abs_nonneg _)

abbrev State := Fin 5 → ℝ

/-- Coordinates (G,A,r,u,v) of the divided shooting equation. -/
def flow (m : ℝ) (x : State) : State :=
  ![x 1, x 2 * x 1 / 2 + m * x 3, 6 * x 0 - 2 - x 2 * x 2 / 2,
    x 2 * x 3 - x 0 * x 4, 10 * x 3 - 3 * (x 2 * x 4) / 2]

structure RowBounds (m : ℝ) (w : State) (L : ℝ) : Prop where
  G : 1 ≤ L
  A : (w 2 + w 1) / 2 + |m| ≤ L
  r : 6 + w 2 ≤ L
  u : w 3 + w 2 + w 4 + w 0 ≤ L
  v : 10 + 3 * (w 2 + w 4) / 2 ≤ L

/-- The five bounds used in advance() control the actual vector field on
a closed coordinate box. No differentiability of the box is required. -/
theorem flow_lip {m : ℝ} {x y w : State} (rows : RowBounds m w L)
    (hx : ∀ i, |x i| ≤ w i) (hy : ∀ i, |y i| ≤ w i) :
    ‖flow m x - flow m y‖ ≤ L * ‖x-y‖ := by
  have dif (i : Fin 5) : |x i - y i| ≤ ‖x-y‖ := norm_le_pi_norm (x-y) i
  have prod (i j : Fin 5) : |x i*x j-y i*y j| ≤ (w i+w j)*‖x-y‖ := by
    rw [show x i*x j-y i*y j = x i*(x j-y j)+(x i-y i)*y j by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, add_mul, mul_comm (w j)]
    exact add_le_add (mul_le_mul (hx i) (dif j) (abs_nonneg _) ((abs_nonneg _).trans (hx i)))
      (mul_le_mul (dif i) (hy j) (abs_nonneg _) (norm_nonneg _))
  have hL : 0 ≤ L := zero_le_one.trans rows.G
  have hn := norm_nonneg (x-y)
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hL hn)).mpr
  intro i
  fin_cases i
  · exact (dif 1).trans (le_mul_of_one_le_left hn rows.G)
  · change |x 2 * x 1 / 2 + m * x 3 - (y 2 * y 1 / 2 + m * y 3)| ≤ _
    rw [show x 2 * x 1 / 2 + m * x 3 - (y 2 * y 1 / 2 + m * y 3)
      = (x 2*x 1-y 2*y 1)/2 + m*(x 3-y 3) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),abs_mul]
    linarith only [prod 2 1,mul_le_mul_of_nonneg_left (dif 3) (abs_nonneg m),
      mul_le_mul_of_nonneg_right rows.A hn]
  · change |6 * x 0 - 2 - x 2 * x 2 / 2 - (6 * y 0 - 2 - y 2 * y 2 / 2)| ≤ _
    rw [show 6 * x 0 - 2 - x 2 * x 2 / 2 - (6 * y 0 - 2 - y 2 * y 2 / 2)
      = 6*(x 0-y 0) - (x 2*x 2-y 2*y 2)/2 by ring]
    apply (abs_sub _ _).trans
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),abs_mul,abs_of_pos (by norm_num : (0:ℝ)<6)]
    linarith only [prod 2 2, dif 0, mul_le_mul_of_nonneg_right rows.r hn]
  · change |x 2 * x 3 - x 0 * x 4 - (y 2 * y 3 - y 0 * y 4)| ≤ _
    rw [show x 2 * x 3 - x 0 * x 4 - (y 2 * y 3 - y 0 * y 4)
      = (x 2*x 3-y 2*y 3) - (x 0*x 4-y 0*y 4) by ring]
    apply (abs_sub _ _).trans
    linarith only [prod 2 3,prod 0 4,mul_le_mul_of_nonneg_right rows.u hn]
  · change |10 * x 3 - 3 * (x 2 * x 4) / 2 - (10 * y 3 - 3 * (y 2 * y 4) / 2)| ≤ _
    rw [show 10 * x 3 - 3 * (x 2 * x 4) / 2 - (10 * y 3 - 3 * (y 2 * y 4) / 2)
      = 10*(x 3-y 3) - 3*(x 2*x 4-y 2*y 4)/2 by ring]
    apply (abs_sub _ _).trans
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),abs_mul,abs_mul,
      abs_of_pos (by norm_num : (0:ℝ)<10),abs_of_pos (by norm_num : (0:ℝ)<3)]
    linarith only [prod 2 4, dif 3, mul_le_mul_of_nonneg_right rows.v hn]

/-- Subtracting the first n terms leaves the coefficient tail, with an
explicit t^n factor in its bound. -/
theorem tail_defect {ι : Type} [Fintype ι] {M : ℕ} {c : ι → ℕ → ℝ}
    {g v : ι → ℝ} {t : ℝ} (hh : 0 ≤ h) (hD : 0 ≤ D) (ht : t ∈ Icc (0:ℝ) 1)
    (hg : ∀ i, g i = ∑ j ∈ Finset.range (n+M), c i j * t^j)
    (hv : ∀ i, v i = h * ∑ j ∈ Finset.range n, c i j * t^j)
    (hc : ∀ i, ∑ j ∈ Finset.range M, |c i (n+j)| ≤ D) :
    ‖h • g - v‖ ≤ h * D*t^n := by
  apply power_defect (c := fun i j => h * c i (n+j)) (M := M) (mul_nonneg hh hD) ht
  · intro i
    rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hg i,hv i,Finset.sum_range_add,
      mul_add,add_sub_cancel_left,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => (mul_assoc _ _ _).symm)
  intro i
  simpa only [Finset.mul_sum,abs_mul,abs_of_nonneg hh] using
    mul_le_mul_of_nonneg_left (hc i) hh

/-- A single exact certificate for the divided shooting flow. Coefficients
p and c describe the candidate curve and the field on that curve. The
low-degree terms of the latter give the curve's derivative. This result
does not assume a Lipschitz constant outside the certified box. -/
theorem certified_step {m : ℝ} {w : State} (X P V : ℝ → State)
    {M : ℕ} {p c : Fin 5 → ℕ → ℝ}
    (hb : b ≤ 1) (hh : 0 ≤ h) (hD : 0 ≤ D)
    (hr : exp (h*L) * (h*D) / (n+1) < R)
    (hcX : ContinuousOn X (Icc 0 b)) (hcP : ContinuousOn P (Icc 0 b))
    (hdX : ∀ t ∈ Ico 0 b, HasDerivWithinAt X (h • flow m (X t)) (Ici t) t)
    (hdP : ∀ t ∈ Ico 0 b, HasDerivWithinAt P (V t) (Ici t) t)
    (hi : X 0 = P 0)
    (hp : ∀ t ∈ Ico 0 b, ∀ i, P t i = ∑ j ∈ Finset.range (n+1), p i j * t^j)
    (hg : ∀ t ∈ Ico 0 b, ∀ i, flow m (P t) i = ∑ j ∈ Finset.range (n+M), c i j * t^j)
    (hv : ∀ t ∈ Ico 0 b, ∀ i, V t i = h * ∑ j ∈ Finset.range n, c i j * t^j)
    (hw : ∀ i, (∑ j ∈ Finset.range (n+1), |p i j|) + R ≤ w i)
    (hc : ∀ i, ∑ j ∈ Finset.range M, |c i (n+j)| ≤ D)
    (rows : RowBounds m w L)
    {x : ℝ} (hx : x ∈ Icc 0 b) :
    ‖X x - P x‖ ≤ exp (h*L) * (h*D) / (n+1) := by
  have hL := zero_le_one.trans rows.G
  have hR : 0 ≤ R := le_trans (by positivity) hr.le
  have ht1 (t : ℝ) (ht : t ∈ Ico 0 b) : t ∈ Icc (0:ℝ) 1 := ⟨ht.1, ht.2.le.trans hb⟩
  refine step_error (flow m) X P V hb hh hL hD hr hcX hcP hdX hdP hi ?_ ?_ hx
  · intro t ht y hy
    have box (i : Fin 5) : |P t i| + R ≤ w i := by
      refine le_trans (add_le_add_left ?_ R) (hw i)
      rw [hp t ht i]
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul,abs_pow,abs_of_nonneg ht.1]
      exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ ht.1 (ht1 t ht).2)
    apply flow_lip rows
    · intro i
      have ed : |y i - P t i| ≤ ‖y - P t‖ := norm_le_pi_norm (y-P t) i
      linarith only [abs_sub_abs_le_abs_sub (y i) (P t i),ed,hy,box i]
    intro i
    exact (le_add_of_nonneg_right hR).trans (box i)
  exact fun t ht => tail_defect hh hD (ht1 t ht) (hg t ht) (hv t ht) hc

def candidate (n : ℕ) (p : Fin 5 → ℕ → ℝ) (t : ℝ) : State :=
  fun i => ∑ j ∈ Finset.range (n+1), p i j * t^j

theorem candidate_deriv {p c : Fin 5 → ℕ → ℝ}
    (recurrence : ∀ i, ∀ j < n, p i (j+1) = h / (j+1) * c i j) (t : ℝ) :
    HasDerivAt (candidate n p)
      (fun i => h * ∑ j ∈ Finset.range n, c i j * t^j) t := by
  apply hasDerivAt_pi.mpr
  intro i
  unfold candidate
  simp only [Finset.sum_range_succ' (fun j => p i j * _^j) n, pow_zero, mul_one,
    Finset.mul_sum]
  apply HasDerivAt.add_const
  apply HasDerivAt.fun_sum
  intro j hj
  convert! (hasDerivAt_pow (j+1) t).const_mul (p i (j+1)) using 1
  rw [recurrence i j (Finset.mem_range.mp hj), Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
  have hpos : 0 < (j:ℝ)+1 := by positivity
  field_simp

/-- Numeric checks on coefficients suffice once c is identified as the
coefficient array of the vector field at the polynomial candidate. -/
theorem recurrence_step {m : ℝ} {w : State} (X : ℝ → State)
    {M : ℕ} {p c : Fin 5 → ℕ → ℝ}
    (hb : b ≤ 1) (hh : 0 ≤ h) (hD : 0 ≤ D)
    (hr : exp (h*L) * (h*D) / (n+1) < R)
    (hcX : ContinuousOn X (Icc 0 b))
    (hdX : ∀ t ∈ Ico 0 b, HasDerivWithinAt X (h • flow m (X t)) (Ici t) t)
    (hi : ∀ i, X 0 i = p i 0)
    (recurrence : ∀ i, ∀ j < n, p i (j+1) = h / (j+1) * c i j)
    (hg : ∀ t ∈ Ico 0 b, ∀ i,
      flow m (candidate n p t) i = ∑ j ∈ Finset.range (n+M), c i j * t^j)
    (hw : ∀ i, (∑ j ∈ Finset.range (n+1), |p i j|) + R ≤ w i)
    (hc : ∀ i, ∑ j ∈ Finset.range M, |c i (n+j)| ≤ D)
    (rows : RowBounds m w L)
    {x : ℝ} (hx : x ∈ Icc 0 b) :
    ‖X x - candidate n p x‖ ≤ exp (h*L) * (h*D) / (n+1) := by
  refine certified_step X (candidate n p)
    (fun t i => h * ∑ j ∈ Finset.range n, c i j * t^j)
    hb hh hD hr hcX ?_ hdX (fun t _ => (candidate_deriv recurrence t).hasDerivWithinAt)
    ?_ (fun _ _ _ => rfl) hg (fun _ _ _ => rfl) hw hc rows hx
  · exact fun t _ => (candidate_deriv recurrence t).continuousAt.continuousWithinAt
  funext i
  simp [hi i,candidate,Finset.sum_range_succ']

#print axioms fence_deriv
#print axioms fence_le
#print axioms tube
#print axioms step_error
#print axioms power_defect
#print axioms flow_lip
#print axioms tail_defect
#print axioms certified_step
#print axioms candidate_deriv
#print axioms recurrence_step

end PC3461.Projection.Middle
