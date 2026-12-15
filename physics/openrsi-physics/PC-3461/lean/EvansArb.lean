import EvansArbRows
import EvansCollars

/-! Uniform, kernel-checked mass estimates for the two concrete arrays of
scaled coefficient errors. The rational sparse input to each side encodes
(B_{j+1} − f_{j+1} B₀) r^{j+1}, after conjugation and f₀ normalization.
The derivation of the sparse tables from the metric remains external. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace PC3461.Evans.Arb

def mono (s : Rate) : Fin 6 → ℝ :=
  ![1, 1 / k s, k s, w s / k s, w s, (w s)^2]

theorem w_bounds (s : Rate) : 242084/10^8 ≤ w s ∧ w s ≤ 242085/10^8 := by
  have hm : Monotone w := fun _ _ h => div_le_div_of_nonneg_right h (Real.sqrt_nonneg _)
  constructor
  · exact le_trans (by norm_num : (242084:ℝ)/10^8 ≤
      242084719576797398107370307859260454573724127535 / 10^50)
      (w_lower.1.trans (hm s.property.1))
  · exact (hm s.property.2).trans (w_upper.2.trans (by norm_num))

theorem k_bounds (s : Rate) : 98414/10^8 ≤ k s ∧ k s ≤ 1/1000 := by
  obtain ⟨ha,hb⟩ := w_bounds s
  have h : (k s)^2 = (w s)^2 * (2793/16900) := by
    rw [k, mul_pow, Real.sq_sqrt (by norm_num)]
  have hp := (k_pos s).le
  rw [← sq_le_sq₀ (by norm_num) hp, ← sq_le_sq₀ hp (by norm_num), h]
  have hwa := pow_le_pow_left₀ (by norm_num) ha 2
  have hwb := pow_le_pow_left₀ (show 0 ≤ w s by linarith) hb 2
  constructor <;> linarith

theorem mono_bound (s : Rate) (i : Fin 6) : |mono s i| ≤ (unitCap i : ℝ)/10^6 := by
  have hk := k_pos s
  obtain ⟨ha,hb⟩ := w_bounds s
  obtain ⟨hc,hd⟩ := k_bounds s
  have hw : 0 < w s := by linarith
  fin_cases i <;> norm_num [mono, unitCap, abs_of_pos, hw, hk, abs_of_nonneg]
  · rw [← one_div, div_le_iff₀ hk]
    linarith
  · linarith
  · rw [div_le_iff₀ hk]
    linarith
  · linarith
  · linarith [pow_le_pow_left₀ hw.le hb 2]

/-- Order the two ten-component blocks by amplitude, then momentum. -/
def slot : Fin 20 → Horizon.Jet →ₗ[ℝ] ℝ :=
  Fin.append
    (fun i : Fin 10 => (LinearMap.proj i).comp (LinearMap.fst ℝ Horizon.Ten Horizon.Ten))
    (fun i : Fin 10 => (LinearMap.proj i).comp (LinearMap.snd ℝ Horizon.Ten Horizon.Ten))

theorem slot_bound (i : Fin 20) (x : Horizon.Jet) : |slot i x| ≤ ‖x‖ := by
  rw [← Real.norm_eq_abs, Prod.norm_def]
  induction i using Fin.addCases (m := 10) (n := 10) with
  | left j =>
    rw [slot, Fin.append_left]
    exact (norm_le_pi_norm x.1 j).trans (le_max_left _ _)
  | right j =>
    rw [slot, Fin.append_right]
    exact (norm_le_pi_norm x.2 j).trans (le_max_right _ _)

def eval (s : Rate) : Row → Horizon.Jet →ₗ[ℝ] ℝ
  | [] => 0
  | a :: tail => ((a.num : ℝ) * mono s a.kind) • slot a.column + eval s tail

theorem eval_bound (s : Rate) (r : Row) (x : Horizon.Jet) :
    |eval s r x| ≤ units r / (10^6:ℝ) * ‖x‖ := by
  induction r with
  | nil => simp [eval, units]
  | cons a r ih =>
    simp only [eval, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    apply (abs_add_le _ _).trans
    have ha : (a.num.natAbs : ℝ) = |(a.num : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    rw [abs_mul, abs_mul, units, Nat.cast_add, Nat.cast_mul, ha]
    apply (add_le_add (mul_le_mul
      (mul_le_mul_of_nonneg_left (mono_bound s a.kind) (abs_nonneg _))
      (slot_bound a.column x) (abs_nonneg _) (by positivity)) ih).trans
    exact le_of_eq (by ring)

def block (s : Rate) (r : Fin 20 → Row) (d : ℕ) : Horizon.Jet →L[ℝ] Horizon.Jet :=
  Horizon.cl ((d : ℝ)⁻¹ •
    (LinearMap.pi (fun i : Fin 10 => eval s (r (Fin.castAdd 10 i)))).prod
    (LinearMap.pi (fun i : Fin 10 => eval s (r (Fin.natAdd 10 i)))))

theorem block_bound (s : Rate) (r : Fin 20 → Row) {d c : ℕ} (hd : 0 < d)
    (h : ∀ i, units (r i) * 10^6 ≤ c * d) :
    ‖block s r d‖ ≤ (c : ℝ) / 10^12 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  have h₁ (i : Fin 20) : ‖(d : ℝ)⁻¹ * eval s (r i) x‖ ≤ c / (10^12:ℝ) * ‖x‖ := by
    have h₂ : (units (r i) : ℝ) * 10^6 ≤ (c : ℝ) * d := by exact_mod_cast h i
    have h₃ : 0 < (d : ℝ) := by exact_mod_cast hd
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr h₃), inv_mul_le_iff₀ h₃]
    refine (eval_bound s (r i) x).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have hp : 0 ≤ (c:ℝ)/10^12 * ‖x‖ := by positivity
  rw [Prod.norm_def]
  exact max_le ((pi_norm_le_iff_of_nonneg hp).mpr fun i => h₁ (Fin.castAdd 10 i))
    ((pi_norm_le_iff_of_nonneg hp).mpr fun i => h₁ (Fin.natAdd 10 i))

def C (b : Side) (s : Rate) (j : Fin 17) : Horizon.Jet →L[ℝ] Horizon.Jet :=
  match b with
  | .inner => block s (inner j) (innerDen j)
  | .outer => block s (outer j) (outerDen j)

def cap : Side → Fin 17 → ℕ
  | .inner => innerCap
  | .outer => outerCap

theorem C_bound (b : Side) (s : Rate) (j : Fin 17) :
    ‖C b s j‖ ≤ cap b j / (10^12:ℝ) := by
  cases b with
  | inner => exact block_bound s (inner j) (inner_pos j) (inner_rows j)
  | outer => exact block_bound s (outer j) (outer_pos j) (outer_rows j)

theorem cap_sum (b : Side) : (∑ j, cap b j / (10^12:ℝ)) ≤ budget b := by
  cases b <;> norm_num [cap, innerCap, outerCap, budget, Fin.sum_univ_succ]

theorem mass_bound (b : Side) (s : Rate) : Horizon.mass (C b s) ≤ budget b :=
  (Finset.sum_le_sum (fun j _ => C_bound b s j)).trans (cap_sum b)

#print axioms w_bounds
#print axioms k_bounds
#print axioms mono_bound
#print axioms eval_bound
#print axioms block_bound
#print axioms C_bound
#print axioms cap_sum
#print axioms mass_bound
end PC3461.Evans.Arb
