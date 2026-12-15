import EvansJetMap
import EvansPrefixReal

/-! Exact leading action and cancellation in the cubic comparison. -/
open Finset
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
noncomputable section
namespace PC3461.Evans.Pack

theorem generator_eq (b : Side) (s : Rate) (q : Horizon.Jet) (i : Fin 20) :
    ∑ j, leading b s i j * flatten q j = -flatten (generator b s q) i := by
  rw [flatten_vec, flatten_vec (generator b s q)]
  cases b with
  | inner =>
    fin_cases i <;>
      norm_num [leading, leadingNum, Fin.sum_univ_succ, generator, Horizon.scaledK,
        Horizon.conj, Horizon.cl, Horizon.K, Horizon.leading, Horizon.scale_apply,
        Horizon.weights, Horizon.A] <;> ring
  | outer =>
    fin_cases i <;>
      norm_num [leading, leadingNum, Fin.sum_univ_succ, generator, Infinity.M₀]

theorem constant_num (b : Side) (s : Rate) (i j : Fin 20) :
    (numForm b i j 0).eval s = leading b s i j := by
  rw [numForm, Form.plus_eval (head_pos _ _ _ _) (tail_pos _ _ _ _), headForm_eq,
    tailForm, Fin.cons_zero, Form.zero_eval, add_zero, denForm_eq, Arb.den_zero,
    Fin.val_zero, pow_zero, one_mul, mul_one]

theorem constant_inner (s : Rate) (i j : Fin 20) :
    (system .inner s).a i j 0 = leading .inner s i j := by
  exact constant_num .inner s i j

theorem constant_outer (s : Rate) (i j : Fin 20) :
    (system .outer s).a i j 0 = 0 := Form.zero_eval _

theorem inner_head : ∀ i, s20 (fun j =>
    (if j = i then leadingNum .inner i j else |leadingNum .inner i j|) *
      ↑(inner 0 j)) ≤ 0 := by decide +kernel

theorem inner_leading (s : Rate) : Leading (system .inner s) inner := by
  intro i
  have h := (Int.cast_le (R := ℝ)).mpr (inner_head i)
  rw [s20_spec, Int.cast_sum, Int.cast_zero] at h
  have hk := k_pos s
  let C : ℝ := (k s / 5130) / 10^8
  apply le_trans _ (mul_nonpos_of_nonpos_of_nonneg h (by unfold C; positivity : 0 ≤ C))
  rw [sum_mul]
  apply sum_le_sum
  intro j _
  apply le_of_eq
  rw [mag, constant_inner, leading, weight, Int.cast_mul, Int.cast_natCast]
  split
  · unfold C; ring
  · rw [abs_mul, abs_of_pos (by positivity : 0 < k s / 5130), Int.cast_abs]
    unfold C
    ring

theorem outer_leading (s : Rate) : Leading (system .outer s) outer := by
  intro i
  simp [mag, constant_outer]

#print axioms generator_eq
#print axioms inner_leading
#print axioms outer_leading
end PC3461.Evans.Pack
