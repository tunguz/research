import AxisHolomorphic
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries

/- Cauchy bounds in the normalized complex polydisk, including the
   degree-62 remainder at the numerical cut in SHOT_EXAMPLES.md. -/
open Set Metric
set_option autoImplicit false
noncomputable section
namespace PC3461.Projection.Volterra

def term (f : ℂ → E) (z : ℂ) (n : ℕ) : E :=
  (n.factorial : ℂ)⁻¹ • z^n • iteratedDeriv n f 0

def partialSum (f : ℂ → E) (z : ℂ) (N : ℕ) : E :=
  ∑ n ∈ Finset.range N, term f z n

variable {r : ℝ} {f : ℂ → E} {z : ℂ}

theorem extend_cont (u : OnDisk r) : ContinuousOn (extend u) (closedBall 0 r) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact u.continuous.congr fun x => (on_disk u x.property).symm

theorem term_small (hr : 0 < r) (h : DiffContOnCl ℂ f (ball 0 r))
    (hs : ∀ x ∈ sphere 0 r, ‖f x‖ ≤ 1) (n : ℕ) (z : ℂ) :
    ‖term f z n‖ ≤ (‖z‖/r)^n := by
  have hi := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr h hs
  rw [term, norm_smul, norm_inv, Complex.norm_natCast, norm_smul, norm_pow]
  calc
    _ ≤ (n.factorial : ℝ)⁻¹ * (‖z‖^n * (n.factorial * 1/r^n)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi (by positivity)) (by positivity)
    _ = _ := by
      rw [div_pow]
      have hp : (n.factorial:ℝ) ≠ 0 := by positivity
      field_simp

theorem general_tail {u : OnDisk r} (hr : 0 < r) (hu : u ∈ hol r) (hb : ‖u‖ ≤ 1)
    (hz : ‖z‖ < r) (N : ℕ) :
    ‖partialSum (extend u) z N - extend u z‖ ≤ (‖z‖/r)^N/(1-‖z‖/r) := by
  have hc : DiffContOnCl ℂ (extend u) (ball 0 r) :=
    ⟨hu,(extend_cont u).mono closure_ball_subset_closedBall⟩
  have hs (x : ℂ) (hx : x ∈ sphere 0 r) : ‖extend u x‖ ≤ 1 := by
    rw [on_disk u (sphere_subset_closedBall hx)]
    exact (u.norm_coe_le_norm _).trans hb
  have hk : HasSum (term (extend u) z) (extend u z) := by
    simpa only [sub_zero] using! Complex.hasSum_taylorSeries_on_ball
      hc.differentiableOn (mem_ball_zero_iff.mpr hz)
  have hbb (n : ℕ) : ‖term (extend u) z n‖ ≤ 1 * (‖z‖/r)^n := by
    rw [one_mul]
    exact term_small hr hc hs n z
  simpa only [one_mul, partialSum] using
    norm_sub_le_of_geometric_bound_of_hasSum ((div_lt_one hr).mpr hz) hbb hk N

theorem degree62 {g a m : ℂ} (h : Small g a m)
    {u : Ball (disk (1/256) (by norm_num))}
    (hu : IntegralSolution (divided g a m) u) :
    ‖partialSum (extend u.val) (1/1024) 63 - extend u.val (1/1024)‖ ≤
      (1/4:ℝ)^63 * (4/3) := by
  have hd := solution_hol (divided_rule h) (div_diff _ _ _) hu
  have hz : ‖(1/1024:ℂ)‖ < (1/256:ℝ) := by norm_num
  have he := general_tail (u := u.val) (by norm_num) hd
    (mem_closedBall_zero_iff.mp u.property) hz 63
  exact he.trans (by norm_num)

#print axioms extend_cont
#print axioms term_small
#print axioms general_tail
#print axioms degree62
end PC3461.Projection.Volterra
