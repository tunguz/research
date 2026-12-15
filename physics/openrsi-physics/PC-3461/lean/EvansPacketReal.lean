import EvansWitness
import EvansCost
import Mathlib.Tactic.FieldSimp

/-! Interpret checked integer packets as real trial polynomials. -/
open Polynomial Finset
set_option autoImplicit false
set_option exponentiation.threshold 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
noncomputable section
namespace PC3461.Evans.Pack

abbrev Vec := Fin 20 → ℝ
abbrev Coeff := Fin 20 → Fin 20 → Vec
abbrev Curve := Fin 20 → ℝ[X]
def S : ℝ := 2^416
theorem Spos : 0 < S := by unfold S; positivity

def liftPoly (p : ℤ[X]) := p.map (Int.castRingHom ℝ)
def point (a : Row) : Vec := fun j => (a j : ℝ)/S
def proposal (p : Row) : Curve := fun i => C S⁻¹ * liftPoly (trial p i)

def localVar (c m : ℕ) : ℝ[X] := C (m:ℝ)⁻¹ * (X + C (c:ℝ))

def series (d : Vec) (z : ℝ[X]) := ∑ k, C (d k) * z^k.val

def discrepancy (c m : ℕ) (a : Coeff) (g : Vec) (p : Curve) (i : Fin 20) : ℝ[X] :=
  (∑ j, series (a i j) (localVar c m) * p j) -
    C (m:ℝ) * series g (localVar c m) * derivative (p i)

theorem Bound.lift {p : ℤ[X]} {n r : ℕ} (h : Bound p n r) :
    Cost (liftPoly p) (n*(r:ℝ)) := by
  have hh : (liftPoly p).natDegree < n :=
    lt_of_le_of_lt natDegree_map_le h.degree
  have hc (i) : |(liftPoly p).coeff i| ≤ (r:ℝ) := by
    rw [liftPoly, coeff_map, Int.coe_castRingHom]
    change |(p.coeff i : ℝ)| ≤ (r:ℝ)
    exact_mod_cast h.small i
  rw [Polynomial.as_sum_range_C_mul_X_pow' _ hh]
  simpa only [card_range] using Cost.many (range n)
    (fun i _ => (Cost.mono ((liftPoly p).coeff i) i).le (hc i))

theorem localVar_cost {c m : ℕ} (hc : c+1 ≤ m) :
    Cost (localVar c m) 1 := by
  have hm : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  refine ((Cost.constant (m:ℝ)⁻¹).mul (Cost.var.add (Cost.constant (c:ℝ)))).le ?_
  rw [abs_of_pos (inv_pos.mpr hm), abs_of_nonneg (by positivity : 0 ≤ (c:ℝ)),
    inv_mul_le_iff₀ hm, mul_one, add_comm]
  exact_mod_cast hc

theorem series_cost {z : ℝ[X]} (hz : Cost z 1) {d : Vec} {t : ℝ} (h : ∀ j, |d j| ≤ t) :
    Cost (series d z) (20*t) := by
  apply Cost.twenty
  intro j
  simpa using (Cost.const_le (h j)).mul (hz.pow j.val)

theorem proposal_bounds {c m : ℕ} {a : Grid} {g p : Row} (h : check c m a g p) (i : Fin 20) :
    Cost (proposal p i) (10^13) ∧ Cost (derivative (proposal p i)) (10^16) := by
  have hd := trial_bound h.1 i
  have h1 := (Cost.constant S⁻¹).mul hd.lift
  have h2 := (Cost.constant S⁻¹).mul hd.deriv.lift
  constructor
  · apply h1.le
    norm_num [S, offset]
  rw [proposal, derivative_C_mul, liftPoly, derivative_map]
  apply h2.le
  norm_num [S, offset]

theorem proposal_eval (p : Row) (i : Fin 20) (t : ℤ) :
    (proposal p i).eval (t:ℝ) = (↑(eval t (trial p i)) : ℝ)/S := by
  rw [proposal, eval_mul, eval_C, liftPoly, eval_map, div_eq_inv_mul]
  exact congrArg (S⁻¹ * ·) (eval₂_at_apply (Int.castRingHom ℝ) t)

theorem localVar_eval (c m : ℕ) (u : ℝ) :
    (localVar c m).eval u = (u+c)/m := by
  rw [localVar, eval_mul, eval_C, eval_add, eval_X, eval_C, div_eq_inv_mul]

theorem series_eval (d : Vec) (z : ℝ[X]) (u : ℝ) :
    (series d z).eval u = ∑ k, d k * z.eval u ^ k.val := by
  simp only [series, eval_finsetSum, eval_mul, eval_C, eval_pow]

theorem affine_real (c m : ℕ) (a : Row) (hm : 0 < m) :
    series (point a) (localVar c m) =
      C (S⁻¹ * ((m:ℝ)^20)⁻¹) * liftPoly (affine c m a) := by
  have h : 0 < (m:ℝ) := by exact_mod_cast hm
  rw [series, liftPoly, affine, Polynomial.map_sum, mul_sum]
  apply sum_congr rfl
  intro j _
  simp only [point, localVar, mul_pow, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, Int.coe_castRingHom,
    Int.cast_mul, Int.cast_pow, Int.cast_natCast, Nat.cast_pow, ← C_pow, ← mul_assoc, ← map_mul]
  congr 2
  have he : (m:ℝ)^20 = (m:ℝ)^(20-j.val) * (m:ℝ)^j.val := by
    rw [← pow_add, Nat.sub_add_cancel j.isLt.le]
  rw [he, inv_pow]
  field_simp

theorem defect_real (c m : ℕ) (a : Grid) (g p : Row) (i : Fin 20) (hm : 0 < m) :
    discrepancy c m (fun i j => point (a i j)) (point g) (proposal p) i =
      C (S⁻¹ * ((m:ℝ)^20)⁻¹ * S⁻¹) * liftPoly (defect c m a g p i) := by
  simp only [discrepancy, affine_real _ _ _ hm, proposal, derivative_C_mul, liftPoly, derivative_map,
    defect, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Int.coe_castRingHom,
    Int.cast_natCast, Polynomial.map_sum, mul_sub, mul_sum, map_mul]
  refine congrArg₂ (fun x y : ℝ[X] => x-y) ?_ ?_
  · exact sum_congr rfl fun j _ => mul_mul_mul_comm _ _ _ _
  · apply show ∀ r t m u v : ℝ[X], m * (r * u) * (t * v) = r * t * (m * u * v) from
      fun _ _ _ _ _ => by ring

theorem integer_cost {c m : ℕ} {a : Grid} {g p : Row}
    (hc : c ≤ 3) (hm : m ≤ 2^20) (hm0 : 0 < m)
    (ha : ∀ i j, inputOK (a i j)) (hg : inputOK g) (ht : check c m a g p) (i : Fin 20) :
    Cost (discrepancy c m (fun i j => point (a i j)) (point g) (proposal p) i) (1/10^94) := by
  rw [defect_real _ _ _ _ _ _ hm0]
  have h := (check_sound hc hm hm0 ha hg ht i).lift
  apply ((Cost.constant _).mul h).le
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm0
  have hs := Spos
  rw [abs_of_pos (by positivity : 0 < S⁻¹ * ((m:ℝ)^20)⁻¹ * S⁻¹)]
  simp only [radius, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  field_simp
  norm_num [S]

#print axioms proposal_bounds
#print axioms integer_cost
end PC3461.Evans.Pack
