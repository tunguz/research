import EvansFence

/-! Propagate a componentwise error estimate along one interval, using
an exact solution which need not equal an approximate value at a knot. -/
open Polynomial Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace PC3461.Evans.Pack

structure Trace (T : System) (v : Vec) where
  y : ℝ → Vec
  z : ℝ → Vec
  cont : ∀ i, ContinuousOn (fun x => y x i) (Ioc (0:ℝ) 1)
  deriv : ∀ x ∈ Ioo (0:ℝ) 1, ∀ i, HasDerivAt (fun t => y t i) (z x i) x
  eqn : ∀ x ∈ Ioo (0:ℝ) 1, ∀ i, value T.g x * z x i = act T x (y x) i
  start : ∀ i, ∃ K : ℝ, ∀ᶠ x in 𝓝[>] (0:ℝ), |y x i - v i| ≤ K*x

def arg (c m : ℕ) (x : ℝ) := m*x-c
def approx (c m : ℕ) (P : Curve) (x : ℝ) : Vec :=
  fun i => (P i).eval (arg c m x)
def tangent (c m : ℕ) (P : Curve) (x : ℝ) : Vec :=
  fun i => m * (derivative (P i)).eval (arg c m x)

theorem approx_deriv (c m : ℕ) (P : Curve) (x : ℝ) (i : Fin 20) :
    HasDerivAt (fun t => approx c m P t i) (tangent c m P x i) x := by
  have h : HasDerivAt (arg c m) (m:ℝ) x := by
    exact (((hasDerivAt_id' x).const_mul (m:ℝ)).sub_const (c:ℝ)).congr_deriv (mul_one _)
  exact ((P i).hasDerivAt _ |>.comp x h).congr_deriv (mul_comm _ _)

variable {T : System} {v : Vec} {a b r : ℝ} {c m : ℕ}

theorem trace_error (Y : Trace T v) (P : Curve) (hm : 0 < m)
    (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) (i : Fin 20) :
    value T.g x * (Y.z x - tangent c m P x) i - act T x (Y.y x - approx c m P x) i =
      (discrepancy c m T.a T.g P i).eval (arg c m x) := by
  have e : (arg c m x + c)/m = x := by
    rw [arg, sub_add_cancel, mul_div_cancel_left₀ _ (by positivity : (m:ℝ) ≠ 0)]
  rw [Pi.sub_apply, mul_sub, Y.eqn _ hx]
  simp only [discrepancy, eval_sub, eval_finsetSum, eval_mul, eval_C, series_eval,
    localVar_eval, e, act, value, Pi.sub_apply, approx, tangent, mul_sub, Finset.sum_sub_distrib]
  rw [sub_sub_sub_cancel_left]
  ring

theorem trace_compare (Y : Trace T v) (P : Curve) (D : Fence T)
    (hm : 0 < m) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1) (hr : 0 < r)
    (h0 : ∀ i, |Y.y a i - approx c m P a i| ≤ r * D.d a i)
    (hf : ∀ x ∈ Ico a b, ∀ i, |(discrepancy c m T.a T.g P i).eval (arg c m x)| < r*x^2) :
    ∀ i, |Y.y b i - approx c m P b i| ≤ r * D.d b i := by
  have ht {x} (hx : x ∈ Ico a b) : x ∈ Ioo (0:ℝ) 1 :=
    ⟨ha.trans_le hx.1, hx.2.trans_le hb⟩
  apply D.compare (E := Y.y - approx c m P) (E' := Y.z - tangent c m P) ha hab hb hr _ _ _ h0
  · intro i
    exact ((Y.cont i).mono (fun _ hu => ⟨ha.trans_le hu.1,hu.2.trans hb⟩)).sub
      (fun x _ => (approx_deriv c m P x i).continuousAt.continuousWithinAt)
  · exact fun x hx i => (Y.deriv _ (ht hx) i).sub (approx_deriv _ _ _ _ _)
  · intro x hx i
    change |value T.g x * (Y.z x - tangent c m P x) i -
      act T x (Y.y x - approx c m P x) i| < r*x^2
    rw [trace_error Y P hm x (ht hx) i]
    exact hf x hx i

theorem linear_start {f : ℝ → ℝ} {d : ℝ} (h : HasDerivAt f d 0) :
    ∃ K : ℝ, ∀ᶠ x in 𝓝[>] (0:ℝ), |f x - f 0| ≤ K*x := by
  refine ⟨|d|+1, ?_⟩
  have ht : Tendsto (slope f 0) (𝓝[>] (0:ℝ)) (𝓝 d) :=
    (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl (0:ℝ))).mp h.hasDerivWithinAt
  filter_upwards [ht.abs.eventually (gt_mem_nhds (lt_add_one |d|)), self_mem_nhdsWithin] with x hx hxt
  have hp : 0 < x := hxt
  rw [slope_def_field, sub_zero, abs_div, abs_of_pos hp] at hx
  exact ((div_lt_iff₀ hp).mp hx).le

theorem trace_start (Y : Trace T v) (P : Curve) (D : Fence T) (m : ℕ)
    (h : term P 0 = v) (hr : 0 < r) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), ∀ i, |Y.y x i - approx 0 m P x i| ≤ r*D.d x i := by
  apply eventually_all.mpr
  intro i
  obtain ⟨K,hk⟩ := Y.start i
  obtain ⟨L,hl⟩ := linear_start (approx_deriv 0 m P 0 i)
  have he : approx 0 m P 0 i = v i := by
    simpa [term, coeff_zero_eq_eval_zero, approx, arg] using congrFun h i
  filter_upwards [hk,hl,D.near ((K+L)/r) i] with x ha hb hc
  simp only [he] at hb
  apply (abs_sub_le _ (v i) _).trans
  rw [abs_sub_comm (v i)]
  apply (add_le_add ha hb).trans
  rw [← add_mul, ← div_le_iff₀' hr, mul_div_right_comm]
  exact hc

#print axioms trace_compare
#print axioms trace_start
end PC3461.Evans.Pack
