import EvansPrefixReal
import EvansFence
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! A common comparison function is used across all subdivisions. Its
fractional power dominates any linear startup error at zero. -/
open Finset Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace PC3461.Evans.Pack

def envelope (D : Cubic) (x : ℝ) : Vec :=
  fun i => ∑ n, x ^ rate n * weight D i n
def envelopeDeriv (D : Cubic) (x : ℝ) : Vec :=
  fun i => ∑ n, rate n * x ^ (rate n - 1) * weight D i n

variable {T : System} {D : Cubic} {a : Grid} {g : Row} {x : ℝ}

theorem envelope_deriv (D : Cubic) (hx : 0 < x) (i : Fin 20) :
    HasDerivAt (fun y => envelope D y i) (envelopeDeriv D x i) x :=
  HasDerivAt.fun_sum fun n _ =>
    (Real.hasDerivAt_rpow_const (p := rate n) (Or.inl hx.ne')).mul_const (weight D i n)

theorem envelope_start (hs : Sizes D) (hx : 0 < x) (i : Fin 20) :
    x^((3:ℝ)/4)/10 ≤ envelope D x i := by
  have h : (1:ℝ)/10 ≤ weight D i 0 := by
    have he : (10:ℝ)^7 ≤ (D 0 i:ℝ) := by exact_mod_cast (hs _ _).1
    unfold weight
    linarith
  have hh : rate 0 = 3/4 := by norm_num [rate]
  rw [div_eq_mul_one_div]
  apply (mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hx.le _)).trans
  rw [← hh]
  exact single_le_sum (f := fun n => x^rate n * weight D i n)
    (fun n _ => mul_nonneg (Real.rpow_nonneg hx.le _) (weight_nonneg _ _ _)) (mem_univ 0)

theorem envelope_low (hs : Sizes D) (hx : x ∈ Ioc (0:ℝ) 1) (i) :
    x/10 ≤ envelope D x i := by
  apply le_trans _ (envelope_start hs hx.1 i)
  apply div_le_div_of_nonneg_right _ (by norm_num)
  simpa using Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2 (by norm_num : (3:ℝ)/4 ≤ 1)

theorem envelope_high (hs : Sizes D) (i) : envelope D 1 i ≤ 10^13 := by
  have h (n) : (1:ℝ)^rate n * weight D i n ≤ 10^12 := by
    have he : (D n i:ℝ) ≤ (10:ℝ)^20 := by exact_mod_cast (hs _ _).2
    rw [Real.one_rpow, one_mul, weight]
    linarith
  exact (sum_le_card_nsmul univ _ _ (fun n _ => h n)).trans (by norm_num)

theorem envelope_near (hs : Sizes D) (C : ℝ) (i) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), C*x ≤ envelope D x i := by
  have hc : Tendsto (fun x => C*x^((1:ℝ)/4)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa [Real.zero_rpow (by norm_num : (1:ℝ)/4 ≠ 0)] using
      tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0:ℝ))
        ((Real.continuousAt_rpow_const 0 (1/4) (Or.inr (by norm_num))).const_mul C).tendsto
  filter_upwards [hc.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/10)),self_mem_nhdsWithin]
    with x hx hx'
  have hp : 0 < x := hx'
  have he : x^((1:ℝ)/4) * x^((3:ℝ)/4) = x := by
    rw [← Real.rpow_add hp, show (1:ℝ)/4+3/4=1 by norm_num,Real.rpow_one]
  have h := mul_le_mul_of_nonneg_right hx.le (Real.rpow_nonneg hp.le ((3:ℝ)/4))
  rw [mul_assoc, he] at h
  exact h.trans (by rw [one_div, inv_mul_eq_div]; exact envelope_start hs hp i)

theorem next_eval (T : System) (x : ℝ) :
    value T.g x = (∑ k : Fin 20, nextCoeff T.g k * x^k.val) * x := by
  rw [value, Fin.sum_univ_succ, T.gzero, zero_mul, zero_add, Fin.sum_univ_castSucc (n := 19)]
  have h (i : Fin 19) : nextCoeff T.g i.castSucc = T.g i.succ := by
    rw [nextCoeff, dite_eq_left (show i.castSucc.val + 1 < 20 from Nat.succ_lt_succ i.isLt)]
    rfl
  have hl : nextCoeff T.g (Fin.last 19) = 0 := rfl
  rw [hl, zero_mul, add_zero, sum_mul]
  apply sum_congr rfl
  intro i _
  rw [h, Fin.val_castSucc, Fin.val_succ, pow_succ, mul_assoc]

theorem envelope_identity (T : System) (D : Cubic) (hx : 0 < x) (i) :
    value T.g x * envelopeDeriv D x i - ∑ j, value (mag T i j) x * envelope D x j =
      x^((3:ℝ)/4) * (∑ k, ∑ n, margin T D i k n * x^(k.val+n.val)) := by
  have h₁ : value T.g x * envelopeDeriv D x i =
      ∑ k, ∑ n, x^((3:ℝ)/4) * (nextCoeff T.g k * rate n * weight D i n * x^(k.val+n.val)) := by
    rw [next_eval, mul_assoc, envelopeDeriv, mul_sum, sum_mul_sum]
    apply sum_congr rfl
    intro k _
    apply sum_congr rfl
    intro n _
    rw [Real.rpow_sub_one hx.ne', show x^rate n = _ from Real.rpow_add hx (3/4) n.val,
      Real.rpow_natCast]
    field_simp
    ring
  have h₂ (j) : value (mag T i j) x * envelope D x j =
      ∑ k, ∑ n, x^((3:ℝ)/4) * (mag T i j k * weight D j n * x^(k.val+n.val)) := by
    rw [value, envelope, sum_mul_sum]
    apply sum_congr rfl
    intro k _
    apply sum_congr rfl
    intro n _
    rw [show x^rate n = _ from Real.rpow_add hx (3/4) n.val, Real.rpow_natCast]
    ring
  simp_rw [h₁, h₂]
  conv_lhs => rhs; rw [sum_comm]; arg 2; ext k; rw [sum_comm]
  simp only [margin, mul_sum, sum_mul, sub_mul, mul_sub, sum_sub_distrib]

theorem envelope_inward (h : Tracks T a g) (hs : enough D a g) (he : Leading T D)
    (hx : x ∈ Ioc (0:ℝ) 1) {r : ℝ} (hr : 0 < r) (v : Vec) (i : Fin 20)
    (hv : ∀ j, |v j| ≤ r * envelope D x j) (hi : v i = r * envelope D x i) :
    act T x v i + r*x^2 ≤ value T.g x * (r * envelopeDeriv D x i) := by
  have hA : act T x v i ≤ r * ∑ j, value (mag T i j) x * envelope D x j := by
    rw [act, mul_sum]
    apply sum_le_sum
    intro j _
    rw [value, value, sum_mul, sum_mul, mul_sum]
    apply sum_le_sum
    intro k _
    rw [mag]
    split
    · rename_i e; subst j; rw [hi]; exact le_of_eq (by ring)
    · refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hx.1.le _)]
      apply (mul_le_mul_of_nonneg_left (hv j) (by have := hx.1; positivity)).trans
      exact le_of_eq (by ring)
  have hh : x^2 ≤ value T.g x * envelopeDeriv D x i -
      ∑ j, value (mag T i j) x * envelope D x j := by
    rw [envelope_identity T D hx.1]
    apply le_trans _ (mul_le_mul_of_nonneg_left (compare_margin h hs he i ⟨hx.1.le,hx.2⟩)
      (Real.rpow_nonneg hx.1.le _))
    rw [sq]
    apply mul_le_mul_of_nonneg_right _ hx.1.le
    simpa using Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2 (by norm_num : (3:ℝ)/4 ≤ 1)
  linarith only [hA, mul_le_mul_of_nonneg_left hh hr.le]

def fence (h : Tracks T a g) (hs : enough D a g) (he : Leading T D) (hd : Sizes D) :
    Fence T where
  d := envelope D
  dd := envelopeDeriv D
  deriv _ hx := envelope_deriv D hx.1
  low _ hx := envelope_low hd hx
  high := envelope_high hd
  near := envelope_near hd
  inward _ hx _ hr := envelope_inward h hs he hx hr

#print axioms envelope_inward
#print axioms fence
end PC3461.Evans.Pack
