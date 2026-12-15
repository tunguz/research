import EvansArb
import EvansRecenter

/-! The concrete normalized denominator and parameter dependence.
The 16 integer coefficients are those of the common polynomial after
removing y², in ascending order. At infinity the polynomial reverses. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace PC3461.Evans.Arb
open Volterra

def base : Fin 16 → ℕ :=
  ![21730323062151954432, 111835545429756395520, 264650523859146700800,
    385961344558285440000, 392481352706056600000, 297936991785134800000,
    175812977719209250000, 82578113839926250000, 31259896425789062500,
    9571505466250000000, 2358601063232421875, 460888843994140625,
    69341613769531250, 7610168457031250, 545501708984375, 19073486328125]

def d (j : ℕ) : ℝ := if h : j < 16 then (base ⟨j,h⟩ : ℝ) else 0

def den (b : Side) (s : Rate) (j : Fin 18) : ℝ :=
  match b with
  | .inner => radius^j.val * (d j.val +
      (if j.val = 0 then 0 else d (j.val - 1) / k s)) / d 0
  | .outer => (1/16:ℝ)^j.val * (if j.val ≤ 15 then d (15-j.val) else 0) / d 15

def f (b : Side) (s : Rate) := Horizon.poly (den b s)

theorem poly_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (A : Fin (m+1) → E) : Horizon.poly A 0 = A 0 := by
  rw [Horizon.poly, Fin.sum_univ_succ]
  simp

theorem den_zero (b : Side) (s : Rate) : den b s 0 = 1 := by
  cases b <;> norm_num [den, d, base]

theorem f_zero (b : Side) (s : Rate) : f b s 0 = 1 := by
  rw [f, poly_zero, den_zero]

theorem den_nonneg (b : Side) (s : Rate) (j : Fin 18) : 0 ≤ den b s j := by
  have hd (n : ℕ) : 0 ≤ d n := by unfold d; split <;> positivity
  have hk := k_pos s
  have hr := radius_pos
  cases b with
  | inner =>
    simp only [den]
    apply div_nonneg _ (hd _)
    apply mul_nonneg (pow_nonneg hr.le _)
    apply add_nonneg (hd _)
    split
    · exact le_rfl
    · exact div_nonneg (hd _) hk.le
  | outer =>
    simp only [den]
    apply div_nonneg _ (hd _)
    apply mul_nonneg (by positivity)
    split
    · exact hd _
    · exact le_rfl

theorem f_bound (b : Side) (s : Rate) {t : ℝ} (ht : 0 ≤ t) : 1 ≤ f b s t := by
  rw [f, Horizon.poly, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_smul, den_zero]
  apply le_add_of_nonneg_right
  exact Finset.sum_nonneg fun j _ => mul_nonneg (pow_nonneg ht _) (den_nonneg _ _ _)

theorem den_cont (b : Side) (j : Fin 18) : Continuous (fun s : Rate => den b s j) := by
  have hk : Continuous fun s : Rate => k s := by unfold k w; fun_prop
  cases b with
  | inner =>
    unfold den
    by_cases hj : j.val = 0
    · simp only [ite_eq_left hj]; exact continuous_const
    · simp only [ite_eq_right hj]
      exact (continuous_const.mul
        (continuous_const.add (continuous_const.div hk (fun s => (k_pos s).ne')))).div_const _
  | outer => exact continuous_const

theorem mono_cont (i : Fin 6) : Continuous (fun s : Rate => mono s i) := by
  have hk : Continuous fun s : Rate => k s := by unfold k w; fun_prop
  have hw : Continuous fun s : Rate => w s := by unfold w; fun_prop
  fin_cases i
  · exact continuous_const
  · exact continuous_const.div hk (fun s => (k_pos s).ne')
  · exact hk
  · exact hw.div hk (fun s => (k_pos s).ne')
  · exact hw
  · exact hw.pow 2

theorem eval_cont (r : Row) (x : Horizon.Jet) : Continuous (fun s : Rate => eval s r x) := by
  induction r with
  | nil => exact continuous_const
  | cons a r ih =>
    exact ((continuous_const.mul (mono_cont a.kind)).mul continuous_const).add ih

theorem block_cont (r : Fin 20 → Row) (d : ℕ) :
    Continuous (fun s : Rate => block s r d) := by
  apply continuous_clm_apply.mpr
  intro x
  have h₁ := continuous_pi fun i : Fin 10 => eval_cont (r (Fin.castAdd 10 i)) x
  have h₂ := continuous_pi fun i : Fin 10 => eval_cont (r (Fin.natAdd 10 i)) x
  exact (continuous_const (y := (d:ℝ)⁻¹)).smul (h₁.prodMk h₂)

theorem C_cont (b : Side) (j : Fin 17) : Continuous (fun s : Rate => C b s j) := by
  cases b
  · exact block_cont (inner j) (innerDen j)
  · exact block_cont (outer j) (outerDen j)


theorem f_cont (b : Side) (s : Rate) : Continuous (fun t : J => f b s t.val) :=
  (Horizon.finite_poly (den b s)).smooth.continuous.comp continuous_subtype_val

#print axioms poly_zero
#print axioms f_zero
#print axioms f_bound
#print axioms den_cont
#print axioms C_cont
end PC3461.Evans.Arb
