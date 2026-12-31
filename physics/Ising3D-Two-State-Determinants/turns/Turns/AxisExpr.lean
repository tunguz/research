import Turns.AxisMomentEval

/-!
# Computable expressions for the uniform axis equations

The expression tree records rational constants, variables and ring operations.
Its interpretation is the ordinary rational multivariate polynomial. The tree
itself is computable, including the substitution used to eliminate z.
-/

namespace Turns.Axis

open MvPolynomial Var

/-- Ring syntax for the reduced equations. -/
inductive Expr where
  | const (q : ℚ)
  | var (v : Var)
  | add (x y : Expr)
  | sub (x y : Expr)
  | mul (x y : Expr)
  | pow (x : Expr) (n : ℕ)
  | neg (x : Expr)

/-- Interpret an expression in the polynomial ring used for ideal membership. -/
noncomputable def Expr.eval : Expr → Poly
  | .const q => C q
  | .var v => X v
  | .add p q => p.eval + q.eval
  | .sub p q => p.eval - q.eval
  | .mul p q => p.eval * q.eval
  | .pow p n => p.eval ^ n
  | .neg p => -p.eval

namespace Expr

/-- Skip zero summands before invoking the polynomial evaluator. -/
def consTerm (p q : Expr) : Expr :=
  match p with
  | .const c => if c = 0 then q else .add p q
  | _ => .add p q

theorem eval_consTerm (p q : Expr) : (consTerm p q).eval = p.eval + q.eval := by
  cases p <;> simp only [consTerm, eval]
  split
  · simp_all
  · rfl

/-- Use the kernel's list recursion for all four finite ranges. -/
def sumRange (n : ℕ) (f : ℕ → Expr) : Expr :=
  (List.range n).foldr (fun i q => consTerm (f i) q) (.const 0)

theorem eval_sumRange (n : ℕ) (f : ℕ → Expr) :
    (sumRange n f).eval = ∑ i ∈ Finset.range n, (f i).eval := by
  have h (l : List ℕ) :
      (l.foldr (fun i q => consTerm (f i) q) (.const 0)).eval =
        (l.map (fun i => (f i).eval)).sum := by
    induction l with
    | nil => simp [eval]
    | cons i l ih => rw [List.foldr_cons, eval_consTerm, ih, List.map_cons, List.sum_cons]
  rw [sumRange, h, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]

/-- The uniform fourth coefficient. -/
def fourthExpr : Expr :=
  .mul (.neg (.const 2)) (.sub (.pow (.var x) 2) (.mul (.const 2) (.var y)))

/-- The part independent of z in the uniform sixth coefficient. -/
def sixthExpr (s : ℚ) : Expr :=
  .sub (.mul (.mul (.const 2) (.pow (.var a) 2)) fourthExpr)
    (.mul (.const s) (.mul (.const 4) (.pow (.var d) 2)))

/-- Replacement for z from the sixth equation. -/
def pivotExpr (s : ℚ) : Expr :=
  .mul (.const (pivotScale .uniform s)⁻¹)
    (.sub (sixthExpr s) (.mul (.mul (.const (22/3)) (.var H)) fourthExpr))

theorem eval_fourthExpr : fourthExpr.eval = fourth .uniform := by
  simp [fourthExpr, eval, fourth, obstruction, map_ofNat]

theorem eval_sixthExpr (s : ℚ) : (sixthExpr s).eval = sixthRest .uniform s := by
  simp [sixthExpr, eval, eval_fourthExpr, sixthRest, map_ofNat]

theorem eval_pivotExpr (s : ℚ) : (pivotExpr s).eval = replacement .uniform s := by
  simp [pivotExpr, eval, eval_fourthExpr, eval_sixthExpr, replacement]

/-- Evaluating the reduced expression assigns `pivotExpr s` directly to z.
This avoids a second traversal of the tree. -/
noncomputable def assignment (s : ℚ) (v : Var) : Poly :=
  if v = z then replacement .uniform s else X v

/-- Recurrence for the three power sums after the pivot substitution. -/
def powerExpr (s : ℚ) : ℕ → Expr
  | 0 => .const 3
  | 1 => .var x
  | 2 => .sub (.pow (.var x) 2) (.mul (.const 2) (.var y))
  | n+3 =>
    .add (.sub (.mul (.var x) (powerExpr s (n+2))) (.mul (.var y) (powerExpr s (n+1))))
      (.mul (pivotExpr s) (powerExpr s n))

theorem eval_powerExpr (s : ℚ) (n : ℕ) :
    (powerExpr s n).eval = aeval (assignment s) (powerThree n) := by
  induction n using powerThree.induct with
  | case1 | case2 | case3 => simp [powerExpr, powerThree, eval, assignment, map_ofNat]
  | case4 n h₁ h₂ h₃ =>
    rw [powerExpr, powerThree]
    simp only [eval, eval_pivotExpr, h₁, h₂, h₃, map_add, map_sub, map_mul, aeval_X]
    simp [assignment]

/-- Orbit sum of the three uniform pair weights. -/
def orbitExpr (s : ℚ) (u v w : ℕ) : Expr :=
  let i := u-w
  let j := v-w
  let μ : ℚ := if i = 0 ∧ j = 0 then 6 else if i = j ∨ j = 0 then 2 else 1
  .mul (.mul (.const μ⁻¹) (.pow (pivotExpr s) w))
    (.sub (.mul (powerExpr s i) (powerExpr s j)) (powerExpr s (i+j)))

theorem eval_orbitExpr (s : ℚ) (u v w : ℕ) :
    (orbitExpr s u v w).eval = aeval (assignment s) (orbitSum .uniform u v w) := by
  simp only [orbitExpr, eval, eval_pivotExpr, eval_powerExpr, orbitSum,
    map_mul, map_pow, map_sub, aeval_C, aeval_X, algebraMap_eq]
  simp [assignment]

/-- The rational scalar, including the whole constant-term convolution, is
computed before building the monomial. A zero moment drops the entire term. -/
def groupedExpr (s : ℚ) (n : ℕ) : Expr :=
  sumRange (n/2+1) fun u =>
  sumRange (min u (n/2-u)+1) fun v =>
  sumRange (min v (n/2-u-v)+1) fun w =>
  sumRange ((n-2*(u+v+w))/3+1) fun h =>
    let m := u+v+w+h
    if m = 0 then .const 0 else
    let c := fastMoment s (v+w+h) (w+u+h) (u+v+h) (n/2)
    if c = 0 then .const 0 else
    let f := -c * (m-1).factorial /
      ((u.factorial : ℚ) * v.factorial * w.factorial * h.factorial)
    .mul (.mul (.mul (.const f) (.pow (.var a) (n-2*m-h))) (.pow (.var d) h))
      (orbitExpr s u v w)

theorem eval_groupedExpr (s : ℚ) (n : ℕ) :
    (groupedExpr s n).eval = aeval (assignment s) (groupedLog .uniform s n) := by
  simp only [groupedExpr, eval_sumRange, groupedLog, map_sum, ↓reduceIte, fastMoment_eq]
  iterate 4
    apply Finset.sum_congr rfl
    intro i _
  split
  · simp [eval]
  split
  · simp_all only [neg_zero, zero_mul, zero_div, map_zero, eval]
  · simp only [eval, eval_orbitExpr, map_mul, map_pow, aeval_C, aeval_X, algebraMap_eq]
    simp [assignment]

/-- The logarithm expression, using closed forms at orders four and six. -/
def logExpr (s : ℚ) (n : ℕ) : Expr :=
  if n = 4 then fourthExpr
  else if n = 6 then .sub (sixthExpr s) (.mul (.const (pivotScale .uniform s)) (pivotExpr s))
  else groupedExpr s n

theorem eval_logExpr (s : ℚ) (n : ℕ) :
    (logExpr s n).eval = aeval (assignment s) (axisLog .uniform s n) := by
  unfold logExpr axisLog
  split
  · simp [eval_fourthExpr, fourth, obstruction, assignment]
  split
  · simp only [eval, eval_sixthExpr, eval_pivotExpr, map_sub, map_mul, aeval_C, algebraMap_eq]
    simp [pivotTerm, sixthRest, fourth, obstruction, assignment, algebraMap_eq]
  · exact eval_groupedExpr s n

end Expr

/-- Computable polynomial syntax for any reduced uniform equation. -/
def uniformExpr (s : ℚ) (n : ℕ) : Expr :=
  .sub (Expr.logExpr s n) (.mul (.mul (.const (axisPressure n / 3))
    (.pow (.var H) (n/2-2))) Expr.fourthExpr)

/-- The executable expression agrees with the equation in the certificate ideal. -/
theorem eval_uniformExpr (s : ℚ) (n : ℕ) :
    (uniformExpr s n).eval = reduceEquation .uniform s (equation .uniform s n) := by
  change _ = aeval (Expr.assignment s) (equation .uniform s n)
  simp only [uniformExpr, Expr.eval, Expr.eval_logExpr, Expr.eval_fourthExpr,
    equation, map_sub, map_mul, map_pow, aeval_X, aeval_C, algebraMap_eq]
  simp [fourth, obstruction, Expr.assignment]

end Turns.Axis
