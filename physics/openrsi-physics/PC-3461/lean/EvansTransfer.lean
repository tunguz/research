import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- The ordinary-interval estimate in research/exterior/kerr_evans/README.md.
Normalize a panel to [0, 1]. Index a residual coefficient by its exponent,
so its contribution to the endpoint bound has denominator i + 1. -/
open Set
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace PC3461.Evans.Transfer

section Barrier

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Exponential comparison with an explicit primitive of the forcing bound.
Only right derivatives of the error trajectory are required. -/
theorem gronwall {f f' : ℝ → E} {K : ℝ} {P p : ℝ → ℝ}
    (hK : 0 ≤ K) (hf : ContinuousOn f (Icc 0 1))
    (hd : ∀ t ∈ Ico (0 : ℝ) 1, HasDerivWithinAt f (f' t) (Ici t) t)
    (hinit : ‖f 0‖ ≤ P 0) (hP : ∀ t, HasDerivAt P (p t) t)
    (hp : ∀ t ∈ Ico (0 : ℝ) 1, 0 ≤ p t)
    (hbound : ∀ t ∈ Ico (0 : ℝ) 1, ‖f' t‖ ≤ K * ‖f t‖ + p t) :
    ‖f 1‖ ≤ Real.exp K * P 1 := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let δ := ε / Real.exp K
  have hdpos : 0 < δ := div_pos hε (Real.exp_pos _)
  let B (t : ℝ) := Real.exp (K*t) * (P t + δ*t)
  let B' (t : ℝ) := K * B t + Real.exp (K*t) * (p t + δ)
  have hb (t : ℝ) : HasDerivAt B (B' t) t := by
    refine (((hasDerivAt_id' t).const_mul K).exp.mul
      ((hP t).add ((hasDerivAt_id' t).const_mul δ))).congr_deriv ?_
    dsimp [B', B]
    ring
  have h0 : ‖f 0‖ ≤ B 0 := by simpa [B] using hinit
  have step (t) (ht : t ∈ Ico (0 : ℝ) 1) (he : ‖f t‖ = B t) : ‖f' t‖ < B' t := by
    refine (hbound t ht).trans_lt ?_
    rw [he]
    refine add_lt_add_right ?_ _
    have hnonneg := hp t ht
    have hfac := Real.one_le_exp (mul_nonneg hK ht.1)
    exact (lt_add_of_pos_right (p t) hdpos).trans_le
      (le_mul_of_one_le_left (by positivity) hfac)
  have h := image_norm_le_of_norm_deriv_right_lt_deriv_boundary hf hd h0 hb step
    (right_mem_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1))
  refine h.trans_eq ?_
  simp [B, δ, mul_add, mul_div_cancel₀, (Real.exp_pos K).ne']

/-- Time-dependent majorant for a polynomial residual. -/
def forcing (s : Finset ℕ) (r : ℕ → E) (t : ℝ) : ℝ :=
  ∑ i ∈ s, t ^ i * ‖r i‖

/-- Its primitive, normalized to vanish at zero. -/
def budget (s : Finset ℕ) (r : ℕ → E) (t : ℝ) : ℝ :=
  ∑ i ∈ s, t ^ (i+1) * ‖r i‖ / (i+1 : ℝ)

omit [NormedSpace ℝ E] in
theorem budget_deriv (s : Finset ℕ) (r : ℕ → E) (t : ℝ) :
    HasDerivAt (budget s r) (forcing s r t) t := by
  unfold budget forcing
  apply HasDerivAt.fun_sum
  intro i _
  refine (((hasDerivAt_pow (i+1) t).mul_const ‖r i‖).div_const (i+1 : ℝ)).congr_deriv ?_
  rw [Nat.add_sub_cancel, Nat.cast_add_one]
  field_simp

theorem polynomial_norm_le (s : Finset ℕ) (r : ℕ → E) {t : ℝ} (ht : 0 ≤ t) :
    ‖∑ i ∈ s, t ^ i • r i‖ ≤ forcing s r t := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_smul, Real.norm_of_nonneg (pow_nonneg ht _), forcing, le_refl]


/-- Finite coefficient lists are zero based and the upper limit is exclusive. -/
def poly (n : ℕ) (a : ℕ → E) (t : ℝ) : E :=
  ∑ i ∈ Finset.range n, t ^ i • a i

def diff (c : ℕ → E) (i : ℕ) : E := (i+1 : ℝ) • c (i+1)

theorem poly_deriv (d : ℕ) (c : ℕ → E) (t : ℝ) :
    HasDerivAt (poly (d+1) c) (poly d (diff c) t) t := by
  have h : poly (d+1) c = fun x : ℝ =>
      (∑ i ∈ Finset.range d, x ^ (i+1) • c (i+1)) + c 0 := by
    funext x
    unfold poly
    rw [Finset.sum_range_succ', pow_zero, one_smul]
  rw [h]
  apply HasDerivAt.add_const
  unfold poly
  apply HasDerivAt.fun_sum
  intro i _
  refine ((hasDerivAt_pow (i+1) t).smul_const _).congr_deriv ?_
  rw [Nat.add_sub_cancel, Nat.cast_add_one, diff, smul_smul, mul_comm]

theorem poly_zero (d : ℕ) (c : ℕ → E) : poly (d+1) c 0 = c 0 := by
  simp [poly, Finset.sum_range_succ']

theorem poly_one (n : ℕ) (c : ℕ → E) :
    poly n c 1 = ∑ i ∈ Finset.range n, c i := by simp [poly]

theorem poly_norm_le (n : ℕ) (a : ℕ → E) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖poly n a t‖ ≤ ∑ i ∈ Finset.range n, ‖a i‖ := by
  refine (polynomial_norm_le (Finset.range n) a ht.1).trans ?_
  exact Finset.sum_le_sum fun _ _ =>
    mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ ht.1 ht.2)

def convolve (n m : ℕ) (u : ℕ → ℕ → E) (k : ℕ) : E :=
  ∑ p ∈ (Finset.range n ×ˢ Finset.range m) with p.1+p.2 = k, u p.1 p.2

theorem regroup {n m N : ℕ} (h : n+m ≤ N) (u : ℕ → ℕ → E) (t : ℝ) :
    poly N (convolve n m u) t =
    ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range m, t ^ (i+j) • u i j := by
  let s := Finset.range n ×ˢ Finset.range m
  have maps (p : ℕ × ℕ) (hp : p ∈ s) : p.1+p.2 ∈ Finset.range N := by
    rw [Finset.mem_range]
    exact lt_of_lt_of_le (Nat.add_lt_add (Finset.mem_range.mp
      (Finset.mem_product.mp hp).1) (Finset.mem_range.mp (Finset.mem_product.mp hp).2)) h
  rw [← Finset.sum_product' _ _ (fun i j => t ^ (i+j) • u i j),
    ← Finset.sum_fiberwise_of_maps_to (g := fun p => p.1+p.2) maps]
  unfold poly convolve
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [(Finset.mem_filter.mp hp).2]

theorem poly_smul {n m N : ℕ} (h : n+m ≤ N) (a : ℕ → ℝ) (c : ℕ → E) (t : ℝ) :
    poly n a t • poly m c t =
      poly N (convolve n m fun i j => a i • c j) t := by
  rw [regroup h, poly, Finset.sum_smul]
  simp only [poly, Finset.smul_sum, smul_eq_mul, smul_smul, pow_add]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_right_comm]

end Barrier

section Algebra

variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E]

theorem poly_mul {n m N : ℕ} (h : n+m ≤ N) (a c : ℕ → E) (t : ℝ) :
    poly n a t * poly m c t =
      poly N (convolve n m fun i j => a i * c j) t := by
  rw [regroup h, poly, Finset.sum_mul]
  simp only [poly, Finset.mul_sum, Algebra.smul_mul_assoc,
    mul_smul_comm, smul_smul, pow_add, mul_comm (G := ℝ)]

/-- Coefficients of AT - gT' for a degree d trial. -/
def residual (n m d : ℕ) (a : ℕ → E) (g : ℕ → ℝ) (c : ℕ → E) (k : ℕ) : E :=
  convolve n (d+1) (fun i j => a i * c j) k -
  convolve m d (fun i j => g i • diff c j) k

theorem residual_eq {n m d N : ℕ} (ha : n+(d+1) ≤ N) (hg : m+d ≤ N)
    (a : ℕ → E) (g : ℕ → ℝ) (c : ℕ → E) (t : ℝ) :
    poly n a t * poly (d+1) c t - poly m g t • poly d (diff c) t =
      poly N (residual n m d a g c) t := by
  rw [poly_mul ha, poly_smul hg]
  simp only [poly, residual, smul_sub, Finset.sum_sub_distrib]


theorem denominator {m : ℕ} {g : ℕ → ℝ}
    (g0 : g 0 = 1) (gpos : ∀ i ∈ Finset.range m, 0 ≤ g (i+1))
    {t : ℝ} (ht : 0 ≤ t) : 1 ≤ poly (m+1) g t := by
  rw [poly, Finset.sum_range_succ', pow_zero, one_smul, g0]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun i hi =>
    mul_nonneg (pow_nonneg ht _) (gpos i hi))

/-- A posteriori estimate for an arbitrary polynomial trial sharing the initial
value. No vanishing of residual terms or special choice of step size is assumed. -/
theorem panel_full {n m d N : ℕ}
    (a : ℕ → E) (g : ℕ → ℝ) (c : ℕ → E) (Y Y' : ℝ → E)
    (ha : n+(d+1) ≤ N) (hg : m+1+d ≤ N)
    (g0 : g 0 = 1) (gpos : ∀ i ∈ Finset.range m, 0 ≤ g (i+1))
    (hy : ContinuousOn Y (Icc 0 1))
    (hdy : ∀ t ∈ Ico (0 : ℝ) 1, HasDerivWithinAt Y (Y' t) (Ici t) t)
    (hinit : Y 0 = c 0)
    (hode : ∀ t ∈ Ico (0 : ℝ) 1, poly (m+1) g t • Y' t = poly n a t * Y t) :
    ‖Y 1 - ∑ i ∈ Finset.range (d+1), c i‖ ≤
      Real.exp (∑ i ∈ Finset.range n, ‖a i‖) *
      ∑ k ∈ Finset.range N, ‖residual n (m+1) d a g c k‖ / (k+1 : ℝ) := by
  let T := poly (d+1) c
  let T' := poly d (diff c)
  let R := residual n (m+1) d a g c
  let s := Finset.range N
  let K := ∑ i ∈ Finset.range n, ‖a i‖
  have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have h0 : ‖(Y-T) 0‖ ≤ budget s R 0 := by simp [T, hinit, poly_zero, budget]
  have hcont : ContinuousOn (Y-T) (Icc 0 1) :=
    hy.sub fun t _ => (poly_deriv d c t).continuousAt.continuousWithinAt
  have hd (t) (ht : t ∈ Ico (0 : ℝ) 1) :
      HasDerivWithinAt (Y-T) ((Y'-T') t) (Ici t) t :=
    (hdy t ht).sub (poly_deriv d c t).hasDerivWithinAt
  have hp (t) (ht : t ∈ Ico (0 : ℝ) 1) : 0 ≤ forcing s R t :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (pow_nonneg ht.1 _) (norm_nonneg _)
  have hbound (t) (ht : t ∈ Ico (0 : ℝ) 1) :
      ‖(Y'-T') t‖ ≤ K * ‖(Y-T) t‖ + forcing s R t := by
    have hg1 := denominator g0 gpos ht.1
    have he : poly (m+1) g t • (Y'-T') t =
        poly n a t * (Y-T) t + poly N R t := by
      simp only [Pi.sub_apply, smul_sub, hode t ht, mul_sub]
      rw [show poly N R t = _ from (residual_eq ha hg a g c t).symm]
      dsimp only [T, T']
      abel
    calc
      _ ≤ poly (m+1) g t * ‖(Y'-T') t‖ :=
        le_mul_of_one_le_left (norm_nonneg _) hg1
      _ = ‖poly n a t * (Y-T) t + poly N R t‖ := by
        rw [← he, norm_smul, Real.norm_of_nonneg (zero_le_one.trans hg1)]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add
        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
          (poly_norm_le n a (Ico_subset_Icc_self ht)) (norm_nonneg _)))
        (polynomial_norm_le s R ht.1))
  have result := gronwall hK hcont hd h0 (budget_deriv s R) hp hbound
  simpa only [T, R, s, K, Pi.sub_apply, poly_one, budget, one_pow, one_mul] using result


/-- Terms of gT' in which the denominator has positive degree. -/
def lower (m d : ℕ) (g : ℕ → ℝ) (c : ℕ → E) (k : ℕ) : E :=
  ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range d,
    if i+1+j = k then g (i+1) • diff c j else 0

theorem denominator_step {m d k : ℕ} (g : ℕ → ℝ) (c : ℕ → E)
    (g0 : g 0 = 1) (hk : k < d) :
    convolve (m+1) d (fun i j => g i • diff c j) k =
      lower m d g c k + diff c k := by
  rw [convolve, Finset.sum_filter, Finset.sum_product, Finset.sum_range_succ']
  simp only [zero_add, g0, one_smul, Finset.sum_ite_eq', Finset.mem_range,
    hk, ite_true, lower]

/-- The noncommutative Taylor recursion with g₀ = 1. The coefficient of
degree k+1 is determined by coefficients through degree k. -/
def Recurrence (n m d : ℕ) (a : ℕ → E) (g : ℕ → ℝ) (c : ℕ → E) : Prop :=
  ∀ k < d, c (k+1) = (k+1 : ℝ)⁻¹ •
    (convolve n (d+1) (fun i j => a i * c j) k - lower m d g c k)

theorem cancellation {n m d k : ℕ} {a : ℕ → E} {g : ℕ → ℝ} {c : ℕ → E}
    (g0 : g 0 = 1) (hc : Recurrence n m d a g c) (hk : k < d) :
    residual n (m+1) d a g c k = 0 := by
  rw [residual, denominator_step g c g0 hk, diff, hc k hk,
    smul_smul, mul_inv_cancel₀ (by positivity : (k+1 : ℝ) ≠ 0), one_smul]
  abel

/-- A unit step of the fundamental matrix algorithm. Bound the difference
from the exact step using *only* coefficients outside the matched range. -/
theorem panel {n m d N : ℕ}
    (a : ℕ → E) (g : ℕ → ℝ) (c : ℕ → E) (Y Y' : ℝ → E)
    (ha : n+(d+1) ≤ N) (hg : m+1+d ≤ N)
    (g0 : g 0 = 1) (gpos : ∀ i ∈ Finset.range m, 0 ≤ g (i+1))
    (hy : ContinuousOn Y (Icc 0 1))
    (hdy : ∀ t ∈ Ico (0 : ℝ) 1, HasDerivWithinAt Y (Y' t) (Ici t) t)
    (hinit : Y 0 = c 0)
    (hode : ∀ t ∈ Ico (0 : ℝ) 1, poly (m+1) g t • Y' t = poly n a t * Y t)
    (hc : Recurrence n m d a g c) :
    ‖Y 1 - ∑ i ∈ Finset.range (d+1), c i‖ ≤
      Real.exp (∑ i ∈ Finset.range n, ‖a i‖) *
      ∑ k ∈ Finset.Ico d N, ‖residual n (m+1) d a g c k‖ / (k+1 : ℝ) := by
  have hzero : (∑ k ∈ Finset.range d, ‖residual n (m+1) d a g c k‖ / (k+1 : ℝ)) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    rw [cancellation g0 hc (Finset.mem_range.mp hk), norm_zero, zero_div]
  rw [Finset.sum_Ico_eq_sub _ (show d ≤ N by omega), hzero, sub_zero]
  exact panel_full a g c Y Y' ha hg g0 gpos hy hdy hinit hode
end Algebra

open scoped Matrix.Norms.Operator

section Matrices
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Entrywise interval inflation is valid for the maximum absolute row sum. -/
theorem entry_le (A : Matrix ι ι ℝ) (i j : ι) : |A i j| ≤ ‖A‖ := by
  have h : ‖A i j‖₊ ≤ ‖A‖₊ := by
    rw [Matrix.linfty_opNNNorm_def]
    exact (Finset.single_le_sum (f := fun k => ‖A i k‖₊)
      (fun _ _ => zero_le) (Finset.mem_univ j)).trans
      (Finset.le_sup (f := fun k => ∑ l, ‖A k l‖₊) (Finset.mem_univ i))
  exact_mod_cast h


/-- The row-sum error controls each real matrix entry separately. -/
theorem panel_entry {n m d N : ℕ}
    (a : ℕ → Matrix ι ι ℝ) (g : ℕ → ℝ) (c : ℕ → Matrix ι ι ℝ)
    (Y Y' : ℝ → Matrix ι ι ℝ)
    (ha : n+(d+1) ≤ N) (hg : m+1+d ≤ N)
    (g0 : g 0 = 1) (gpos : ∀ i ∈ Finset.range m, 0 ≤ g (i+1))
    (hy : ContinuousOn Y (Icc 0 1))
    (hdy : ∀ t ∈ Ico (0 : ℝ) 1, HasDerivWithinAt Y (Y' t) (Ici t) t)
    (hinit : Y 0 = c 0)
    (hode : ∀ t ∈ Ico (0 : ℝ) 1, poly (m+1) g t • Y' t = poly n a t * Y t)
    (hc : Recurrence n m d a g c) (i j : ι) :
    |Y 1 i j - (∑ k ∈ Finset.range (d+1), c k) i j| ≤
      Real.exp (∑ k ∈ Finset.range n, ‖a k‖) *
      ∑ k ∈ Finset.Ico d N, ‖residual n (m+1) d a g c k‖ / (k+1 : ℝ) :=
  (entry_le _ i j).trans (panel a g c Y Y' ha hg g0 gpos hy hdy hinit hode hc)

end Matrices

#print axioms gronwall
#print axioms panel_full
#print axioms cancellation
#print axioms panel
#print axioms panel_entry

end PC3461.Evans.Transfer
