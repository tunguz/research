import EvansTransfer
import Mathlib.Analysis.ODE.ExistUnique

/- Existence and uniqueness on an entire normalized ordinary panel. The
matrix coefficient may be large. A bounded cutoff permits one application
of Picard–Lindelöf. A Grönwall bound then removes the cutoff. -/
open Set Metric
open scoped NNReal Matrix.Norms.Operator
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace PC3461.Evans.Transfer

section Cutoff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def weight (R : ℝ) (x : E) : ℝ := max 0 (min 1 (R+1-‖x‖))
private def cap (R : ℝ) (x : E) : E := weight R x • x

omit [NormedSpace ℝ E] in
private theorem weight_abs (R : ℝ) (x : E) : |weight R x| ≤ 1 := by
  rw [weight, abs_of_nonneg (le_max_left _ _)]
  exact max_le zero_le_one (min_le_left _ _)

omit [NormedSpace ℝ E] in
private theorem weight_sub (R : ℝ) (x y : E) : |weight R x - weight R y| ≤ ‖x-y‖ := by
  unfold weight
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
  · simp
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
  · simp
  rw [sub_sub_sub_cancel_left, abs_sub_comm]
  exact abs_norm_sub_norm_le _ _

private theorem cap_eq {R : ℝ} {x : E} (h : ‖x‖ ≤ R) : cap R x = x := by
  rw [cap, weight, min_eq_left (by linarith : 1 ≤ R+1-‖x‖),
    max_eq_right zero_le_one, one_smul]

private theorem cap_le (R : ℝ) (x : E) : ‖cap R x‖ ≤ ‖x‖ := by
  rw [cap, norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (weight_abs R x)

private theorem cap_bound {R : ℝ} (hr : 0 ≤ R) (x : E) : ‖cap R x‖ ≤ R+1 := by
  rcases le_total ‖x‖ (R+1) with h | h
  · exact (cap_le _ _).trans h
  rw [cap, weight, max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr h)), zero_smul,
    norm_zero]
  positivity

private theorem cap_lipschitz (R : ℝ) (x y : E) :
    ‖cap R x - cap R y‖ ≤ (1+‖y‖) * ‖x-y‖ := by
  rw [show cap R x - cap R y = weight R x • (x-y) + (weight R x-weight R y) • y by
      rw [cap, cap, smul_sub, sub_smul]; abel]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, add_mul, mul_comm ‖y‖]
  exact add_le_add (mul_le_mul_of_nonneg_right (weight_abs R x) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (weight_sub R x y) (norm_nonneg _))

end Cutoff

section Linear

variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E]

/-- A continuous bounded matrix coefficient has a solution for every
initial value over the whole unit interval. No smallness of K is needed. -/
theorem linear_exists [CompleteSpace E] {B : ℝ → E} {K : ℝ}
    (hK : 0 ≤ K) (hB : ContinuousOn B (Icc 0 1))
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, ‖B t‖ ≤ K) (x₀ : E) :
    ∃ Y : ℝ → E, Y 0 = x₀ ∧
      ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt Y (B t * Y t) (Icc 0 1) t := by
  let R := ‖x₀‖ * Real.exp K
  have hr : 0 ≤ R := by dsimp [R]; positivity
  let F (t : ℝ) (x : E) := B t * cap R x
  let L : ℝ≥0 := ⟨K * (R+1), by positivity⟩
  let H : ℝ≥0 := ⟨K * (1+(‖x₀‖ + (L : ℝ))), by positivity⟩
  let t₀ : Icc (0 : ℝ) 1 := ⟨0, by simp⟩
  have pic : IsPicardLindelof F t₀ x₀ L 0 L H := by
    constructor
    · intro t ht
      apply LipschitzOnWith.of_dist_le_mul
      intro x _ y hy
      have hdist : ‖y-x₀‖ ≤ (L : ℝ) := by simpa [dist_eq_norm] using mem_closedBall.mp hy
      have hnorm := (norm_le_insert' y x₀).trans (add_le_add_right hdist ‖x₀‖)
      rw [dist_eq_norm, dist_eq_norm]
      dsimp only [F]
      rw [← mul_sub]
      refine (norm_mul_le _ _).trans ?_
      change _ ≤ K * (1+(‖x₀‖ + (L : ℝ))) * ‖x-y‖
      rw [mul_assoc]
      exact mul_le_mul (hb t ht) ((cap_lipschitz R x y).trans
        (mul_le_mul_of_nonneg_right (add_le_add_right hnorm 1) (norm_nonneg _)))
        (norm_nonneg _) hK
    · exact fun x _ => hB.mul continuousOn_const
    · intro t ht x _
      exact (norm_mul_le _ _).trans
        (mul_le_mul (hb t ht) (cap_bound hr x) (norm_nonneg _) hK)
    · simp [t₀]
  obtain ⟨Y, hy, hd⟩ := pic.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  change Y 0 = x₀ at hy
  have hcont : ContinuousOn Y (Icc 0 1) := fun t ht => (hd t ht).continuousWithinAt
  have hright (t) (ht : t ∈ Ico (0 : ℝ) 1) :
      HasDerivWithinAt Y (F t (Y t)) (Ici t) t :=
    (hd t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
  have hbound (t) (ht : t ∈ Ico (0 : ℝ) 1) : ‖F t (Y t)‖ ≤ K * ‖Y t‖ + 0 := by
    rw [add_zero]
    exact (norm_mul_le _ _).trans
      (mul_le_mul (hb t (Ico_subset_Icc_self ht)) (cap_le _ _) (norm_nonneg _) hK)
  refine ⟨Y, hy, fun t ht => ?_⟩
  have bound := norm_le_gronwallBound_of_norm_deriv_right_le hcont hright
    (show ‖Y 0‖ ≤ ‖x₀‖ by rw [hy]) hbound t ht
  rw [gronwallBound_ε0, sub_zero] at bound
  have hY : ‖Y t‖ ≤ R := bound.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_of_le_one_right hK ht.2)) (norm_nonneg _))
  simpa only [F, cap_eq hY] using hd t ht


/-- An exact trajectory on the entire closed unit interval, with its
derivative interpreted relative to the interval at its two endpoints. -/
def Solution (n m : ℕ) (a : ℕ → E) (g : ℕ → ℝ) (x₀ : E) (Y : ℝ → E) : Prop :=
  Y 0 = x₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt Y
    (((poly (m+1) g t)⁻¹ • poly n a t) * Y t) (Icc 0 1) t

theorem coeff_bound {m n : ℕ} {g : ℕ → ℝ} (a : ℕ → E)
    (g0 : g 0 = 1) (gp : ∀ i ∈ Finset.range m, 0 ≤ g (i+1))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖(poly (m+1) g t)⁻¹ • poly n a t‖ ≤ ∑ i ∈ Finset.range n, ‖a i‖ := by
  have h := denominator g0 gp ht.1
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (zero_le_one.trans h))]
  exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ h)).trans
    (poly_norm_le n a ht)

theorem solution_exists [CompleteSpace E] {m : ℕ} (n : ℕ)
    (a : ℕ → E) (g : ℕ → ℝ) (x₀ : E)
    (g0 : g 0 = 1) (gp : ∀ i ∈ Finset.range m, 0 ≤ g (i+1)) :
    ∃ Y, Solution n m a g x₀ Y := by
  let B (t : ℝ) := (poly (m+1) g t)⁻¹ • poly n a t
  have cont : ContinuousOn B (Icc 0 1) := by
    have ha : Continuous (poly n a) := by unfold poly; fun_prop
    have hg : Continuous (poly (m+1) g) := by unfold poly; fun_prop
    exact (hg.continuousOn.inv₀ (fun _ ht =>
      (zero_lt_one.trans_le (denominator g0 gp ht.1)).ne')).smul ha.continuousOn
  exact linear_exists (K := ∑ i ∈ Finset.range n, ‖a i‖)
    (Finset.sum_nonneg fun _ _ => norm_nonneg _) cont
    (fun _ ht => coeff_bound a g0 gp ht) x₀

theorem solution_unique {m n : ℕ} {a : ℕ → E} {g : ℕ → ℝ} {x₀ : E} {Y Z : ℝ → E}
    (g0 : g 0 = 1) (gp : ∀ i ∈ Finset.range m, 0 ≤ g (i+1))
    (hY : Solution n m a g x₀ Y) (hZ : Solution n m a g x₀ Z) :
    EqOn Y Z (Icc 0 1) := by
  let B (t : ℝ) := (poly (m+1) g t)⁻¹ • poly n a t
  let K := ∑ i ∈ Finset.range n, ‖a i‖
  have hyz (t) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt (Y-Z) (B t * (Y-Z) t) (Icc 0 1) t := by
    rw [Pi.sub_apply, mul_sub]
    exact (hY.2 t ht).sub (hZ.2 t ht)
  have hc : ContinuousOn (Y-Z) (Icc 0 1) := fun t ht => (hyz t ht).continuousWithinAt
  have hd (t) (ht : t ∈ Ico (0 : ℝ) 1) :
      HasDerivWithinAt (Y-Z) (B t * (Y-Z) t) (Ici t) t :=
    (hyz t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
  have h0 : (Y-Z) 0 = 0 := by rw [Pi.sub_apply, hY.1, hZ.1, sub_self]
  intro t ht
  apply sub_eq_zero.mp
  exact eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := K) hc hd h0
    (fun _ hs => (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (coeff_bound a g0 gp (Ico_subset_Icc_self hs))
        (norm_nonneg _))) t ht

theorem solution_error {n m d N : ℕ}
    {a : ℕ → E} {g : ℕ → ℝ} {c : ℕ → E} {Y : ℝ → E}
    (ha : n+(d+1) ≤ N) (hg : m+1+d ≤ N)
    (g0 : g 0 = 1) (gp : ∀ i ∈ Finset.range m, 0 ≤ g (i+1))
    (hY : Solution n m a g (c 0) Y)
    (hc : Recurrence n m d a g c) :
    ‖Y 1 - ∑ i ∈ Finset.range (d+1), c i‖ ≤
      Real.exp (∑ i ∈ Finset.range n, ‖a i‖) *
      ∑ k ∈ Finset.Ico d N, ‖residual n (m+1) d a g c k‖ / (k+1 : ℝ) := by
  let Y' (t : ℝ) := ((poly (m+1) g t)⁻¹ • poly n a t) * Y t
  refine panel a g c Y Y' ha hg g0 gp (fun t ht => (hY.2 t ht).continuousWithinAt)
    (fun t ht => (hY.2 t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht)) hY.1 ?_ hc
  intro t ht
  dsimp only [Y']
  rw [Algebra.smul_mul_assoc, smul_smul, mul_inv_cancel₀
    ((zero_lt_one.trans_le (denominator g0 gp ht.1)).ne'), one_smul]


private def nextCoeff (n m d : ℕ) (a : ℕ → E) (g : ℕ → ℝ) (c : ℕ → E) (k : ℕ) :=
  (k+1 : ℝ)⁻¹ • (convolve n (d+1) (fun i j => a i * c j) k - lower m d g c k)

private theorem nextCoeff_congr {k : ℕ} {c b : ℕ → E}
    (h : ∀ j ≤ k, c j = b j) (n m d : ℕ) (a : ℕ → E) (g : ℕ → ℝ) :
    nextCoeff n m d a g c k = nextCoeff n m d a g b k := by
  have h₁ : convolve n (d+1) (fun i j => a i * c j) k =
      convolve n (d+1) (fun i j => a i * b j) k := by
    unfold convolve
    apply Finset.sum_congr rfl
    intro p hp
    have heq := (Finset.mem_filter.mp hp).2
    dsimp only
    rw [h p.2 (by omega)]
  have h₂ : lower m d g c k = lower m d g b k := by
    unfold lower
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    split
    · rw [diff, diff, h (j+1) (by omega)]
    · rfl
  rw [nextCoeff, nextCoeff, h₁, h₂]

/-- The finite Taylor recursion is triangular and solvable. No computability
assumptions on the coefficients are needed. -/
theorem recurrence_exists (n m d : ℕ) (a : ℕ → E) (g : ℕ → ℝ) (x₀ : E) :
    ∃ c, c 0 = x₀ ∧ Recurrence n m d a g c := by
  have partials (q : ℕ) : ∃ c : ℕ → E, c 0 = x₀ ∧
      ∀ k < q, c (k+1) = nextCoeff n m d a g c k := by
    induction q with
    | zero => exact ⟨fun _ => x₀, rfl, fun k hk => by omega⟩
    | succ q ih =>
      obtain ⟨c, h0, hc⟩ := ih
      let b (i : ℕ) := if i ≤ q then c i else nextCoeff n m d a g c q
      have hb (i : ℕ) (hi : i ≤ q) : b i = c i := by simp [b, hi]
      refine ⟨b, (hb 0 (Nat.zero_le _)).trans h0, ?_⟩
      intro k hk
      rw [nextCoeff_congr (fun j hj => hb j (by omega : j ≤ q)) n m d a g]
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with h | h
      · exact (hb _ h).trans (hc k h)
      · subst k
        simp [b]
  exact partials d

theorem recurrence_unique {n m d : ℕ} {a : ℕ → E} {g : ℕ → ℝ} {c b : ℕ → E}
    (hc : Recurrence n m d a g c) (hb : Recurrence n m d a g b)
    (h0 : c 0 = b 0) : ∀ k ≤ d, c k = b k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    cases k with
    | zero => exact h0
    | succ j =>
      refine (hc j hk).trans (Eq.trans ?_ (hb j hk).symm)
      exact nextCoeff_congr (fun i hi => ih i (by omega) (by omega)) n m d a g

end Linear

/-- For every real square polynomial panel of the stated denominator shape
and any degree, the fundamental solution exists and is unique on [0,1].
There is a Taylor approximation whose full remainder controls each entry. -/
theorem fundamental {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} (n d : ℕ)
    (a : ℕ → Matrix ι ι ℝ) (g : ℕ → ℝ)
    (g0 : g 0 = 1) (gp : ∀ i ∈ Finset.range m, 0 ≤ g (i+1)) :
    ∃ (Y : ℝ → Matrix ι ι ℝ) (c : ℕ → Matrix ι ι ℝ),
      Solution n m a g 1 Y ∧ (∀ Z, Solution n m a g 1 Z → EqOn Y Z (Icc 0 1)) ∧
      c 0 = 1 ∧ Recurrence n m d a g c ∧
      ∀ i j, |Y 1 i j - (∑ k ∈ Finset.range (d+1), c k) i j| ≤
        Real.exp (∑ k ∈ Finset.range n, ‖a k‖) *
        ∑ k ∈ Finset.Ico d (max n m + d + 1), ‖residual n (m+1) d a g c k‖ / (k+1 : ℝ) := by
  obtain ⟨Y, hY⟩ := solution_exists n a g 1 g0 gp
  obtain ⟨c, hc0, hc⟩ := recurrence_exists n m d a g 1
  refine ⟨Y, c, hY, fun _ hZ => solution_unique g0 gp hY hZ, hc0, hc, fun i j => ?_⟩
  have hY' : Solution n m a g (c 0) Y := hc0.symm ▸ hY
  exact (entry_le _ i j).trans (solution_error (by omega) (by omega) g0 gp hY' hc)


#print axioms linear_exists
#print axioms solution_exists
#print axioms solution_unique
#print axioms recurrence_exists
#print axioms recurrence_unique
#print axioms solution_error
#print axioms fundamental

end PC3461.Evans.Transfer
