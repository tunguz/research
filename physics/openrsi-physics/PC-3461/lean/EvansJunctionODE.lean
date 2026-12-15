import EvansJunctionInfinity
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Basic

/-! Termwise solution of the normalizable equation near conformal infinity. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Set
namespace PC3461.Evans.Infinity

def value (c : Sequence) (z : ℝ) : Jet := ∑' n, z^n • c n
def tailValue (H : Tail) (z : ℝ) : Jet →L[ℝ] Jet := ∑' n, z^n • H n

private theorem conv_antidiag {f : ℕ × ℕ → Jet} (hf : Summable f) :
    ∑' p, f p = ∑' n, ∑ i ∈ Finset.range (n+1), f (i,n-i) := by
  let e := Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)
  rw [← e.tsum_eq f]
  refine (e.summable_iff.mpr hf).tsum_sigma.trans ?_
  apply tsum_congr
  intro n
  rw [tsum_fintype, ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ f (i,j))]
  conv_rhs => rw [← Finset.sum_finset_coe]
  rfl

private theorem cauchy {z : ℝ} {c : Sequence} {H : Tail}
    (hc : Summable (fun n ↦ z^n • c n)) (hh : Summable (fun n ↦ z^n • H n)) :
    z • (tailValue H z) (value c z) = ∑' n, z^(n+1) • forcing H (n+1) c := by
  let f : ℕ × ℕ → Jet := fun p ↦ z • ((z^p.2 • H p.2) (z^p.1 • c p.1))
  have hf : Summable f := by
    have h := hc.norm.mul_of_nonneg hh.norm (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    apply Summable.of_norm_bounded (h.mul_left ‖z‖)
    intro p
    unfold f
    rw [norm_smul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [mul_comm]
    exact ContinuousLinearMap.le_opNorm _ _
  have he (i : ℕ) :
      ∑' j, f (i,j) = z • (tailValue H z) (z^i • c i) := by
    let ev := ContinuousLinearMap.apply ℝ Jet (z^i • c i)
    change ∑' j, z • ev (z^j • H j) = z • ev (∑' j, z^j • H j)
    rw [Summable.tsum_const_smul _ (ev.summable hh), ev.map_tsum hh]
  have hp : ∑' p, f p = z • (tailValue H z) (value c z) := by
    rw [hf.tsum_prod]
    simp_rw [he]
    rw [Summable.tsum_const_smul _ ((tailValue H z).summable hc), value, (tailValue H z).map_tsum hc]
  rw [← hp, conv_antidiag hf]
  apply tsum_congr
  intro n
  rw [forcing, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  simp only [f, smul_apply, map_smul, smul_smul, Nat.add_sub_cancel,
    ← pow_add, Nat.add_sub_of_le hi', pow_succ, mul_comm z]

def dterm (c : Sequence) (n : ℕ) (z : ℝ) : Jet := ((n:ℝ) * z^(n-1)) • c n

theorem termwise {w K z : ℝ} {H : Tail} {c : Sequence}
    (hc : Formal w H c) (hk : 0 < K) (h : ∀ i, ‖H i‖ ≤ K^(i+1)) (hz : |z| * K < 1) :
    Summable (fun n ↦ dterm c n z) ∧
    HasDerivAt (value c) (∑' n, dterm c n z) z := by
  obtain ⟨R,hr,hr'⟩ := exists_between ((lt_div_iff₀ hk).mpr hz)
  have hR : 0 < R := lt_of_le_of_lt (abs_nonneg z) hr
  have ht : ‖R*K‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact (lt_div_iff₀ hk).mp hr'
  let u : ℕ → ℝ := fun n ↦ ‖(n:ℝ)^1 * (R*K)^n‖ * (‖c 0‖/R)
  have hu : Summable u := (summable_norm_pow_mul_geometric_of_norm_lt_one 1 ht).mul_right _
  have bound : ∀ n y, y ∈ Ioo (-R) R → ‖dterm c n y‖ ≤ u n := by
    intro n y hy
    cases n with
    | zero => simp [dterm,u]
    | succ n =>
      have hy' : |y| ≤ R := (abs_lt.mpr hy).le
      simp only [dterm, u, pow_one, norm_smul, norm_mul, norm_pow, Real.norm_eq_abs,
        Nat.succ_sub_one, abs_of_pos hR, abs_of_pos hk]
      apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) hy' n) (abs_nonneg _))
        (majorant hc hk.le h _) (norm_nonneg _) (by positivity))
      apply le_of_eq
      rw [mul_pow, pow_succ R]
      field_simp
  have hz' : z ∈ Ioo (-R) R := abs_lt.mp hr
  exact ⟨Summable.of_norm_bounded hu (fun n ↦ bound n z hz'),
    hasDerivAt_tsum_of_isPreconnected (g := fun n y ↦ y^n • c n)
      (g' := dterm c) hu isOpen_Ioo isPreconnected_Ioo
      (fun n y _ ↦ (hasDerivAt_pow n y).smul_const (c n)) bound hz'
      (convergent hc hk.le h hz) hz'⟩

theorem tail_convergent {K z : ℝ} {H : Tail}
    (hk : 0 ≤ K) (h : ∀ i, ‖H i‖ ≤ K^(i+1)) (hz : |z| * K < 1) :
    Summable (fun n ↦ z^n • H n) := by
  apply Summable.of_norm_bounded ((summable_geometric_of_lt_one (by positivity) hz).mul_right K)
  intro n
  rw [norm_smul, norm_pow, Real.norm_eq_abs, mul_pow, mul_assoc, ← pow_succ]
  exact mul_le_mul_of_nonneg_left (h _) (by positivity)

theorem radial_equation {w K z : ℝ} {H : Tail} {c : Sequence}
    (hc : Formal w H c) (hk : 0 < K) (h : ∀ i, ‖H i‖ ≤ K^(i+1)) (hz : |z| * K < 1) :
    z • deriv (value c) z = M₀ (value c z) + z • (tailValue H z) (value c z) := by
  have ha := convergent hc hk.le h hz
  have hb := tail_convergent hk.le h hz
  obtain ⟨hd, hd'⟩ := termwise hc hk h hz
  let M : Jet →L[ℝ] Jet := M₀.toContinuousLinearMap
  have hM : M (value c z) = ∑' n, M (z^n • c n) := M.map_tsum ha
  have hM0 : M (c 0) = 0 := hc.1
  have hs : Summable (fun n ↦ z • dterm c n z) := hd.const_smul z
  have hm := M.summable ha
  rw [hd'.deriv, cauchy ha hb]
  change _ = M (value c z) + _
  rw [hM, ← sub_eq_iff_eq_add', ← Summable.tsum_const_smul z hd,
    ← hs.tsum_sub hm, (hs.sub hm).tsum_eq_zero_add]
  simp only [pow_zero, one_smul, hM0, dterm, Nat.cast_zero, zero_mul, zero_smul,
    smul_zero, sub_zero, zero_add]
  apply tsum_congr
  intro n
  rw [← hc.2.2 n, left, map_smul]
  change _ - z^(n+1) • M₀ (c (n+1)) = _
  rw [smul_sub, smul_smul, smul_smul]
  simp only [Nat.succ_sub_one, Nat.cast_add, Nat.cast_one, pow_succ]
  ring_nf

theorem value_zero (c : Sequence) : value c 0 = c 0 := by
  rw [value, tsum_eq_single 0, pow_zero, one_smul]
  intro n hn
  rw [zero_pow hn, zero_smul]

/-- Truncation after degrees 0 through N−1, using the geometric majorant. -/
theorem truncation {w K z : ℝ} {H : Tail} {c : Sequence}
    (hc : Formal w H c) (hk : 0 ≤ K) (h : ∀ i, ‖H i‖ ≤ K^(i+1)) (hz : |z| * K < 1)
    (N : ℕ) :
    ‖value c z - ∑ i ∈ Finset.range N, z^i • c i‖ ≤
      (|z| * K)^N * ‖c 0‖ / (1 - |z| * K) := by
  have ha := convergent hc hk h hz
  have hs := (summable_nat_add_iff N).mpr ha
  have hr : 0 ≤ |z| * K := by positivity
  have hg := (summable_geometric_of_lt_one hr hz).mul_right ((|z| * K)^N * ‖c 0‖)
  rw [value, ← ha.sum_add_tsum_nat_add N, add_sub_cancel_left]
  refine (norm_tsum_le_tsum_norm hs.norm).trans ?_
  have he : ∀ n : ℕ, ‖z^(n+N) • c (n+N)‖ ≤
      (|z| * K)^n * ((|z| * K)^N * ‖c 0‖) := by
    intro n
    rw [← mul_assoc, ← pow_add, mul_pow, norm_smul, norm_pow, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (majorant hc hk h _) (by positivity)
  refine (hs.norm.tsum_le_tsum he hg).trans ?_
  rw [tsum_mul_right, tsum_geometric_of_lt_one hr hz, div_eq_inv_mul]

/-- A normalizable solution germ for each of the five free TT amplitudes.
The geometric estimate on the actual Einstein coefficient tail is a separate input. -/
theorem solution (w : ℝ) (a : Free) {H : Tail} {K : ℝ}
    (hk : 0 < K) (h : ∀ i, ‖H i‖ ≤ K^(i+1)) :
    ∃ V : ℝ → Jet, V 0 = seed w a ∧
      ∀ z : ℝ, |z| * K < 1 → DifferentiableAt ℝ V z ∧
        z • deriv V z = M₀ (V z) + z • (tailValue H z) (V z) := by
  refine ⟨value (series w H a), ?_, ?_⟩
  · rw [value_zero, start]
  intro z hz
  have hc := formal_series w H a
  exact ⟨(termwise hc hk h hz).2.differentiableAt, radial_equation hc hk h hz⟩

#print axioms termwise
#print axioms tail_convergent
#print axioms radial_equation
#print axioms value_zero
#print axioms truncation
#print axioms solution
end PC3461.Evans.Infinity
end
