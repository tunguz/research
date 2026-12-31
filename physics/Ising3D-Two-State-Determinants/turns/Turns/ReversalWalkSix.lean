import Turns.ReversalWalkFourth
import Turns.ReversalWalkDiv
import Mathlib.Algebra.CharP.Lemmas

/-!
# The sixth rooted coefficient modulo three

We rotate each returning six-letter word to a trace-equivalent word, then
delete equal triples. Lean checks the resulting list directly. The remaining
words are repetitions of length-two blocks. Their traces simplify by
Cayley–Hamilton in characteristic three.
-/

noncomputable section
namespace Turns.Reversal
open Walk Matrix MvPolynomial

private def digitCode : RayWord → ℕ
  | [] => 0
  | i :: t => i.val + 3 * digitCode t

private def cycle : RayWord → RayWord
  | [] => []
  | i :: t => t ++ [i]

private def reprCycle : ℕ → RayWord → RayWord
  | 0, l => l
  | n + 1, l =>
    let y := reprCycle n (cycle l)
    if digitCode l ≤ digitCode y then l else y

private def absorb (x : RayWord) : List RayWord → List RayWord
  | [] => [x]
  | [y] => if x = y then [x,y] else [y,x]
  | y::z::t => if x = y then (if x = z then t else x::y::z::t) else y :: absorb x (z::t)

private def reduceWords : List RayWord → List RayWord
  | [] => []
  | x::t => absorb (reprCycle 5 x) (reduceWords t)

/-- The final ray is prescribed. Specializing the last step cuts the
kernel's enumeration from six choices to one at every terminal vertex. -/
private def returns : ℕ → Ray → Site → List RayWord
  | 0, u, d => if -step u + d = 0 then [[kind u start]] else []
  | n + 1, u, d =>
    let branch := fun w => (returns n w (-step u + d)).map (List.cons (kind u w))
    ((branch (0,true) ++ branch (0,false)) ++ (branch (1,true) ++ branch (1,false))) ++
      (branch (2,true) ++ branch (2,false))

private theorem returns_eq (n : ℕ) (u : Ray) (d : Site) :
    visits (n+1) u start d = returns n u d := by
  induction n generalizing u d with
  | zero =>
    by_cases h : -step u + d = 0 <;> simp [visits, returns, h, start]
  | succ n ih =>
    rw [visits, returns]
    simp only [ih]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 5000000 in
private theorem reduced :
    reduceWords (visits 6 start start 0) =
      [[1,1,1,1,1,1], [1,1,1,1,1,1], [2,1,2,1,2,1], [2,2,2,2,2,2]] := by
  rw [show 6 = 5 + 1 from rfl, returns_eq]
  decide +kernel

variable {R : Type*} [CommRing R]

private theorem cycle_trace (a : Fin 3 → Mat R) (l : RayWord) :
    ((cycle l).map a).prod.trace = (l.map a).prod.trace := by
  cases l with
  | nil => rfl
  | cons i t =>
    simp only [cycle, List.map_append, List.map_cons, List.map_nil, List.prod_append,
      List.prod_cons, List.prod_nil, mul_one]
    rw [trace_mul_comm]

private theorem reprCycle_trace (a : Fin 3 → Mat R) (n : ℕ) (l : RayWord) :
    ((reprCycle n l).map a).prod.trace = (l.map a).prod.trace := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    simp only [reprCycle]
    split
    · rfl
    · rw [ih, cycle_trace]

variable [CharP R 3]

private theorem absorb_sum (f : RayWord → R) (x : RayWord) (l : List RayWord) :
    ((absorb x l).map f).sum = f x + (l.map f).sum := by
  induction l with
  | nil => simp [absorb]
  | cons y t ih =>
    cases t with
    | nil =>
      rw [absorb]
      split <;> simp [add_comm]
    | cons z t =>
      rw [absorb]
      split
      · subst y
        split
        · subst z
          simp only [List.map_cons, List.sum_cons]
          have h : (3 : R) = 0 := by simpa using CharP.cast_eq_zero R 3
          linear_combination -(f x) * h
        · rfl
      · rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons]
        ac_rfl

private theorem reduced_sum (a : Fin 3 → Mat R) (l : List RayWord) :
    ((reduceWords l).map fun z => (z.map a).prod.trace).sum =
      (l.map fun z => (z.map a).prod.trace).sum := by
  induction l with
  | nil => rfl
  | cons x t ih =>
    rw [reduceWords, absorb_sum, ih, reprCycle_trace, List.map_cons, List.sum_cons]

private theorem trace_cube (U : Mat R) :
    (U * (U * U)).trace = U.trace ^ 3 := by
  rw [cayley, mul_sub, Matrix.mul_smul, Matrix.mul_smul, mul_one, trace_sub, trace_smul,
    trace_smul, smul_eq_mul, smul_eq_mul, trace_square]
  have h : (3 : R) = 0 := by simpa using CharP.cast_eq_zero R 3
  linear_combination -U.trace * U.det * h

private theorem trace_six_pair (U V : Mat R) :
    (U * (V * (U * (V * (U * V))))).trace = (U * V).trace ^ 3 := by
  simpa only [mul_assoc] using trace_cube (U * V)

theorem block_six (A B C : Mat R) :
    (walkBlock (rule A C (fun _ _ => B)) 6 start start 0).trace =
      (C.trace ^ 2 - 2 * C.det + (B*C).trace - B.trace ^ 2 - B.det)^3 := by
  rw [block_visits, ← reduced_sum, reduced]
  have h₁ : letter A B C 1 = B := rfl
  have h₂ : letter A B C 2 = C := rfl
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons,
    List.sum_nil, mul_one, h₁, h₂, trace_six_pair, trace_square, trace_mul_comm C B]
  have h : (3 : R) = 0 := by simpa using CharP.cast_eq_zero R 3
  have hh : (2 : R) = -1 := by linear_combination h
  have eq :
      C.trace ^ 2 - 2 * C.det + (B*C).trace - B.trace ^ 2 - B.det =
      (B.trace ^ 2 - 2 * B.det) + ((B.trace ^ 2 - 2 * B.det) +
      ((B * C).trace + (C.trace ^ 2 - 2 * C.det))) := by
    rw [hh]
    linear_combination -(B.trace ^ 2 + B.det) * h
  rw [eq]
  simp only [add_zero, add_pow_char]

private def sixthPoly : Poly :=
  (X 2 ^ 2 - 2 * X 5 + X 8 - X 1 ^ 2 - X 4)^3

omit [CharP R 3] in
private theorem sixthPoly_eval (x : Fin 9 → R) :
    eval₂ (Int.castRingHom R) x sixthPoly =
      (x 2 ^ 2 - 2 * x 5 + x 8 - x 1 ^ 2 - x 4)^3 := by
  change eval₂Hom _ _ _ = _
  have h (i : Fin 9) : eval₂Hom (Int.castRingHom R) x (X i) = x i :=
    eval₂_X _ _ _
  simp only [sixthPoly, map_add, map_mul, map_pow, map_sub, map_ofNat, h]

private theorem sixth_dvd : (3 : Poly) ∣ T 6 - sixthPoly := by
  let K := AlgebraicClosure (ZMod 3)
  rw [dvd_iff_map K, map_sub, sub_eq_zero]
  have h₂ : (2 : K) ≠ 0 := by
    simpa only [map_ofNat] using (map_ne_zero_iff (algebraMap (ZMod 3) K)
      (algebraMap (ZMod 3) K).injective).mpr (by decide : (2 : ZMod 3) ≠ 0)
  apply map_ext_of_coords K h₂
  intro A B C
  rw [sixthPoly_eval, ← rooted_eq, block_six]
  rfl

/-- The sixth integral rooted moment specializes in any characteristic-three
ring to the cube of a quadratic polynomial. No matrix lift is required. -/
theorem eval_six (x : Fin 9 → R) :
    eval₂ (Int.castRingHom R) x (T 6) =
      (x 2 ^ 2 - 2 * x 5 + x 8 - x 1 ^ 2 - x 4)^3 := by
  have h := map_dvd (eval₂Hom (Int.castRingHom R) x) sixth_dvd
  have h₃ : (3 : R) = 0 := by simpa using CharP.cast_eq_zero R 3
  rw [map_ofNat, h₃, zero_dvd_iff, map_sub, sub_eq_zero] at h
  rw [← sixthPoly_eval]
  exact h

end Turns.Reversal
