import MiddleContinue
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! The Taylor construction used by advance() in shot_examples.py.
The field is quadratic, so its exact residual coefficients end at degree
2n. For degrees below n the field uses only the coefficients already
computed, as in the five update rows of the finite recurrence. -/
open Set Real Polynomial
set_option autoImplicit false
noncomputable section
namespace PC3461.Projection.Middle

abbrev Coeffs := Fin 5 → ℕ → ℝ

def convolution (a b : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (j+1), a k * b (j-k)

/-- Five rows before multiplication by the integration factor h/(j+1). -/
def update (m : ℝ) (p : Coeffs) (j : ℕ) : State :=
  ![p 1 j, convolution (p 1) (p 2) j / 2 + m * p 3 j,
    6 * p 0 j - (if j = 0 then 2 else 0) - convolution (p 2) (p 2) j / 2,
    convolution (p 2) (p 3) j - convolution (p 0) (p 4) j,
    10 * p 3 j - 3 * convolution (p 2) (p 4) j / 2]

def pad (n : ℕ) (p : Coeffs) : Coeffs := fun i j => if j ≤ n then p i j else 0

def fieldRows (m : ℝ) (n : ℕ) (p : Coeffs) : Coeffs :=
  fun i j => update m (pad n p) j i

def curvePoly (n : ℕ) (p : Coeffs) (i : Fin 5) : ℝ[X] :=
  ∑ j ∈ Finset.range (n+1), monomial j (p i j)

def flowPoly (m : ℝ) (u : Fin 5 → ℝ[X]) : Fin 5 → ℝ[X] :=
  ![u 1, C (1/2) * (u 1 * u 2) + C m * u 3,
    C 6 * u 0 - C 2 - C (1/2) * (u 2 * u 2),
    u 2 * u 3 - u 0 * u 4, C 10 * u 3 - C (3/2) * (u 2 * u 4)]

variable {n j : ℕ} {m h L D R : ℝ} {w x : State} {p q : Coeffs}

theorem curve_coeff (n : ℕ) (p : Coeffs) (i : Fin 5) (j : ℕ) :
    (curvePoly n p i).coeff j = pad n p i j := by
  simp only [curvePoly,finsetSum_coeff,coeff_monomial,Finset.sum_ite_eq',Finset.mem_range,
    Nat.lt_succ_iff,pad]

theorem curve_eval (n : ℕ) (p : Coeffs) (i : Fin 5) (t : ℝ) :
    eval t (curvePoly n p i) = candidate n p t i := by
  simp only [curvePoly,eval_finsetSum,eval_monomial,candidate]

theorem curve_degree (n : ℕ) (p : Coeffs) (i : Fin 5) :
    (curvePoly n p i).natDegree ≤ n := by
  apply natDegree_sum_le_of_forall_le
  intro j hj
  exact (natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))

theorem curve_product (n : ℕ) (p : Coeffs) (i k : Fin 5) (j : ℕ) :
    (curvePoly n p i * curvePoly n p k).coeff j =
      convolution (pad n p i) (pad n p k) j := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [curve_coeff,convolution]

theorem flow_coeff (m : ℝ) (n : ℕ) (p : Coeffs) (i : Fin 5) (j : ℕ) :
    (flowPoly m (curvePoly n p) i).coeff j = fieldRows m n p i j := by
  fin_cases i <;>
    simp [flowPoly,fieldRows,update,coeff_C_mul,curve_product,curve_coeff,coeff_C] <;> ring

theorem flow_eval (m t : ℝ) (n : ℕ) (p : Coeffs) (i : Fin 5) :
    eval t (flowPoly m (curvePoly n p) i) = flow m (candidate n p t) i := by
  fin_cases i <;> simp [flowPoly,flow,curve_eval] <;> ring

theorem flow_degree (m : ℝ) (n : ℕ) (p : Coeffs) (i : Fin 5) :
    (flowPoly m (curvePoly n p) i).natDegree ≤ n+n := by
  let u := curvePoly n p
  have d (k : Fin 5) : (u k).natDegree ≤ n+n :=
    (curve_degree n p k).trans (Nat.le_add_right _ _)
  have d2 (k l : Fin 5) : (u k * u l).natDegree ≤ n+n :=
    natDegree_mul_le.trans (Nat.add_le_add (curve_degree n p k) (curve_degree n p l))
  fin_cases i
  · exact d 1
  · exact (natDegree_add_le _ _).trans (max_le
      ((natDegree_C_mul_le _ _).trans (d2 1 2)) ((natDegree_C_mul_le _ _).trans (d 3)))
  · exact (natDegree_sub_le _ _).trans (max_le
      ((natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (d 0))
        (by rw [natDegree_C]; exact Nat.zero_le _))) ((natDegree_C_mul_le _ _).trans (d2 2 2)))
  · exact (natDegree_sub_le _ _).trans (max_le (d2 2 3) (d2 0 4))
  · exact (natDegree_sub_le _ _).trans (max_le
      ((natDegree_C_mul_le _ _).trans (d 3)) ((natDegree_C_mul_le _ _).trans (d2 2 4)))

theorem field_coefficients (m t : ℝ) (n : ℕ) (p : Coeffs) (i : Fin 5) :
    flow m (candidate n p t) i =
      ∑ j ∈ Finset.range (n+(n+1)), fieldRows m n p i j * t^j := by
  have hdeg : (flowPoly m (curvePoly n p) i).natDegree < n+(n+1) := by
    rw [← Nat.add_assoc]
    exact Nat.lt_succ_of_le (flow_degree m n p i)
  rw [← flow_eval,eval_eq_sum_range' hdeg]
  simp only [flow_coeff]

/-- Degree j of the field never needs input coefficients above j. -/
theorem update_congr (m : ℝ) (he : ∀ i k, k ≤ j → p i k = q i k) :
    update m p j = update m q j := by
  have hc (a b : Fin 5) : convolution (p a) (p b) j = convolution (q a) (q b) j := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [he a k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)),he b (j-k) (Nat.sub_le _ _)]
  have hs (a : Fin 5) := he a j le_rfl
  simp only [update, hc, hs]

theorem field_low (m : ℝ) (p : Coeffs) (hj : j ≤ n) (i : Fin 5) :
    fieldRows m n p i j = update m p j i := by
  have hpad (a : Fin 5) (k : ℕ) (hk : k ≤ j) : pad n p a k = p a k :=
    ite_eq_left (hk.trans hj)
  exact congrFun (update_congr m hpad) i

/-- Exact finite Taylor algorithm. Row j+1 is appended to the array only
after all five row-j field coefficients have been computed. -/
def jet (m h : ℝ) (x : State) : ℕ → Coeffs
  | 0 => fun i k => if k = 0 then x i else 0
  | n+1 =>
    let p := jet m h x n
    fun i k => if k = n+1 then h / (n+1) * update m p n i else p i k

theorem jet_prior (m h : ℝ) (x : State) (n : ℕ) (i : Fin 5) (k : ℕ) (hk : k ≤ n) :
    jet m h x (n+1) i k = jet m h x n i k := by
  rw [jet]
  exact ite_eq_right (Nat.ne_of_lt (Nat.lt_succ_of_le hk))

theorem jet_start (m h : ℝ) (x : State) (n : ℕ) (i : Fin 5) : jet m h x n i 0 = x i := by
  induction n with
  | zero => simp [jet]
  | succ n ih => exact (jet_prior m h x n i 0 (Nat.zero_le _)).trans ih

theorem jet_recurrence (m h : ℝ) (x : State) (i : Fin 5) (hj : j < n) :
    jet m h x n i (j+1) = h / (j+1) * update m (jet m h x n) j i := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ hj)
  | succ n ih =>
    have hjn := Nat.lt_succ_iff.mp hj
    have eq := update_congr m
      (fun a k (hk : k ≤ j) => jet_prior m h x n a k (hk.trans hjn))
    rw [eq]
    rcases hjn.eq_or_lt with he | hlt
    · subst j
      simp only [jet,ite_eq_left rfl]
    rw [jet_prior m h x n i (j+1) hlt,ih hlt]

/-- An independent array satisfying the numerical recurrence has exactly
the same coefficients through the claimed degree. -/
theorem jet_unique (hi : ∀ i, p i 0 = x i)
    (hr : ∀ i, ∀ k < n, p i (k+1) = h / (k+1) * update m p k i)
    (hj : j ≤ n) (i : Fin 5) : p i j = jet m h x n i j := by
  induction j using Nat.strong_induction_on generalizing i with
  | h j ih =>
    cases j with
    | zero => exact (hi i).trans (jet_start m h x n i).symm
    | succ k =>
      have eq := update_congr m
        (fun a l (hl : l ≤ k) => ih l (Nat.lt_succ_of_le hl) (by omega) a)
      rw [hr i k hj,jet_recurrence m h x i hj,eq]

/-- Only the numerical inequalities need certification. Both coefficient
identities of StepData now follow from the explicit finite algorithm. -/
structure Checks (m h L D R : ℝ) (n : ℕ) (w : State) (p : Coeffs) : Prop where
  size : 0 ≤ h
  tail : 0 ≤ D
  guard : exp (h*L) * (h*D) / (n+1) < R
  box : ∀ i, (∑ j ∈ Finset.range (n+1), |p i j|) + R ≤ w i
  defect : ∀ i, ∑ j ∈ Finset.range (n+1), |fieldRows m n p i (n+j)| ≤ D
  rows : RowBounds m w L

theorem step_of_recurrence (checks : Checks m h L D R n w p)
    (hr : ∀ i, ∀ k < n, p i (k+1) = h / (k+1) * update m p k i) :
    StepData m h L D R n (n+1) w p (fieldRows m n p) where
  size := checks.size
  tail := checks.tail
  guard := checks.guard
  recurrence := by
    intro i j hj
    rw [field_low m p hj.le i]
    exact hr i j hj
  field := fun t _ i => field_coefficients m t n p i
  box := checks.box
  defect := checks.defect
  rows := checks.rows

theorem jet_data (checks : Checks m h L D R n w (jet m h x n)) :
    StepData m h L D R n (n+1) w (jet m h x n) (fieldRows m n (jet m h x n)) :=
  step_of_recurrence checks (fun i _ hj => jet_recurrence m h x i hj)

theorem polynomial_step (checks : Checks m h L D R n w (jet m h x n)) :
    ∃ X : ℝ → State, X 0 = x ∧
    (∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt X (h • flow m (X t)) (Icc 0 1) t) ∧
    ∀ t ∈ Icc (0:ℝ) 1, ‖X t - candidate n (jet m h x n) t‖ ≤ exp (h*L)*(h*D)/(n+1) := by
  obtain ⟨X,hX,hd,err⟩ := exists_step (jet_data checks)
  exact ⟨X,hX.trans (funext (jet_start m h x n)),hd,err⟩

#print axioms curve_coeff
#print axioms curve_eval
#print axioms curve_degree
#print axioms curve_product
#print axioms flow_coeff
#print axioms flow_eval
#print axioms flow_degree
#print axioms field_coefficients
#print axioms update_congr
#print axioms field_low
#print axioms jet_prior
#print axioms jet_start
#print axioms jet_recurrence
#print axioms jet_unique
#print axioms step_of_recurrence
#print axioms jet_data
#print axioms polynomial_step

end PC3461.Projection.Middle
