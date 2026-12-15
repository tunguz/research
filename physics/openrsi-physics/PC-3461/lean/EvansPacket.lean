import EvansPackBounds
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Choose.Bounds

/-! Each row of the approximating equation is a polynomial with 20
coefficients. The substitution x=(c+u)/m is cleared by m^20. -/
open Polynomial Finset
set_option autoImplicit false
set_option exponentiation.threshold 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
namespace PC3461.Evans.Pack

abbrev Row := Fin 20 → ℤ
abbrev Grid := Fin 20 → Fin 20 → Row

def radix : ℕ := 2^1536
def offset : ℕ := 2^448
def unitScale : ℕ := 2^416
def radius (m : ℕ) := 2^510 * m^20

def s20 (z : Row) : ℤ :=
  z 0 + z 1 + z 2 + z 3 + z 4 + z 5 + z 6 + z 7 + z 8 + z 9 + z 10 + z 11 + z 12 + z 13 + z 14 + z 15 + z 16 + z 17 + z 18 + z 19

theorem s20_spec (z : Row) : s20 z = ∑ i, z i := by
  simp only [Fin.sum_univ_succ, s20, Finset.univ_eq_empty, sum_empty, add_zero, add_assoc]
  rfl

def shift (c m : ℕ) (a : Row) : ℤ :=
  s20 fun i => a i * (↑(m^(20-i.val) : ℕ) * ↑((radix+c)^i.val : ℕ))

def inputOK (a : Row) : Prop := ∀ i, |a i| ≤ (offset : ℤ)

instance (a : Row) : Decidable (inputOK a) := by unfold inputOK; infer_instance

def check (c m : ℕ) (a : Grid) (g p : Row) : Prop :=
  (∀ j, fits radix 232 offset (p j) = true) ∧
  ∀ i, fits radix 256 (radius m)
    (s20 (fun j => shift c m (a i j) * p j) -
      ↑m * shift c m g * derivAt radix 232 offset (p i)) = true

instance (c m : ℕ) (a : Grid) (g p : Row) : Decidable (check c m a g p) := by
  unfold check
  infer_instance

noncomputable section

def affine (c m : ℕ) (a : Row) : ℤ[X] :=
  ∑ j, C (a j * ↑(m^(20-j.val) : ℕ)) * (X + C (c : ℤ)) ^ j.val

def trial (p : Row) (i : Fin 20) := decode radix 232 offset (p i)

def defect (c m : ℕ) (a : Grid) (g p : Row) (i : Fin 20) :=
  (∑ j, affine c m (a i j) * trial p j) -
    C (m:ℤ) * affine c m g * derivative (trial p i)

theorem eval_affine (c m : ℕ) (a : Row) :
    eval (radix:ℤ) (affine c m a) = shift c m a := by
  simp only [affine, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_add, eval_X,
    shift, s20_spec, Nat.cast_pow, Nat.cast_add, mul_assoc]

variable {c m : ℕ} {g p : Row} {a : Grid}

theorem affine_bound (hc : c ≤ 3) (hm : m ≤ 2^20) (hg : inputOK g) :
    Bound (affine c m g) 20 (2^915) := by
  have h (i : Fin 20) :
      Bound (C (g i * ↑(m^(20-i.val) : ℕ)) * (X + C (c : ℤ)) ^ i.val)
        20 ((offset*((2^20)^20)) * (3^20*2^20)) := by
    have hu (j) : c^(i.val-j) * i.val.choose j ≤ 3^20*2^20 :=
      Nat.mul_le_mul ((Nat.pow_le_pow_left hc _).trans (Nat.pow_le_pow_right (by decide) (by omega)))
        ((Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) i.isLt.le))
    have hv : m^(20-i.val) ≤ (2^20)^20 :=
      (Nat.pow_le_pow_left hm _).trans (Nat.pow_le_pow_right (by decide) (by omega))
    apply Bound.Cmul
    · refine ⟨?_,fun j => ?_⟩
      · rw [natDegree_pow, natDegree_X_add_C, mul_one]
        exact i.isLt
      rw [coeff_X_add_C_pow, abs_mul, abs_pow, abs_of_nonneg (by positivity : 0 ≤ (c:ℤ)),
        abs_of_nonneg (by positivity : 0 ≤ (i.val.choose j:ℤ))]
      exact_mod_cast hu j
    · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (↑(m^(20-i.val):ℕ):ℤ)), Nat.cast_mul]
      exact mul_le_mul (hg _) (by exact_mod_cast hv) (by positivity) (by positivity)
  exact (Bound.sum univ (by decide) (fun i _ => h i)).enlarge le_rfl (by decide)

theorem trial_bound (hp : ∀ j, fits radix 232 offset (p j) = true) (i : Fin 20) :
    Bound (trial p i) 232 offset :=
  decode_bound (w := 1536) (by decide) (by decide) (by decide) (by decide) (hp i)

theorem eval_trial (hp : ∀ j, fits radix 232 offset (p j) = true) (i : Fin 20) :
    eval (radix:ℤ) (trial p i) = p i :=
  decode_eval (by decide) (hp i)

theorem check_sound (hc : c ≤ 3) (hm : m ≤ 2^20) (hm0 : 0 < m)
    (ha : ∀ i j, inputOK (a i j)) (hg : inputOK g) (ht : check c m a g p) (i : Fin 20) :
    Bound (defect c m a g p i) 256 (radius m) := by
  have h1 := Bound.sum univ (by decide) (fun j _ =>
    (affine_bound hc hm (ha i j)).mul (trial_bound ht.1 j))
  have h2 := ((affine_bound hc hm hg).Cmul
    (show |(m:ℤ)| ≤ (↑(2^20:ℕ) : ℤ) by rw [abs_of_nonneg (by positivity)]; exact_mod_cast hm)).mul
      (trial_bound ht.1 i).deriv
  have h3 : Bound (defect c m a g p i) 256 (2^1500) :=
    (h1.sub h2).enlarge (by decide) (by decide)
  have h4 : radius m ≤ 2^1500 :=
    (Nat.mul_le_mul_left (2^510) (Nat.pow_le_pow_left hm 20)).trans (by decide)
  apply certify (w := 1536) (by decide) (by decide) h3 h4 (by unfold radius; positivity)
  have h := ht.2 i
  change fits radix 256 (radius m) (eval (radix:ℤ) _) = true
  rw [radix, s20_spec, derivAt_spec (w := 1536) (by decide) (by decide) (by decide) (by decide) (ht.1 i)] at h
  simp only [defect, eval_sub, eval_finsetSum, eval_mul, eval_C, eval_affine, eval_trial ht.1]
  exact h

#print axioms eval_affine
#print axioms trial_bound
#print axioms check_sound
end
end PC3461.Evans.Pack
