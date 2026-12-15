import EvansGridLaunch

/-! Equality of the differential operators before and after changing the
independent variable on each singular interval. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
noncomputable section
open Finset Set
namespace PC3461.Evans.Pack
open Volterra

theorem num_poly (b : Side) (s : Rate) (x : ℝ) (i j : Fin 20) :
    scalarPoly s (numForm b i j) x =
      leading b s i j * Arb.f b s (freqDen b*x) +
      x * scalarPoly s (correction b i j) x := by
  rw [← den_poly, ← delay_poly]
  have hl (l) : (numForm b i j l).eval s = leading b s i j * (denForm b l).eval s +
      (tailForm b i j l).eval s := by
    rw [numForm, Form.plus_eval (head_pos _ _ _ _) (tail_pos _ _ _ _), headForm_eq, tailForm]
  change _ = _ + scalarPoly s (tailForm b i j) x
  simp only [scalarPoly, hl, add_mul, sum_add_distrib, mul_sum, mul_assoc]

theorem tail_sum (b : Side) (s : Rate) (x : ℝ) (q : Horizon.Jet) (i : Fin 20) :
    ∑ j, (x * scalarPoly s (correction b i j) x) * flatten q j =
      (freqDen b:ℝ)*x * flatten ((Horizon.poly (Arb.C b s) (freqDen b*x)) q) i := by
  simp only [scalarPoly, mul_sum, sum_mul, Horizon.poly, _root_.sum_apply,
    _root_.smul_apply, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  simp only [show ∀ a v : ℝ, x*(a*x^l.val)*v = x^(l.val+1)*(a*v) from fun _ _ => by ring]
  rw [← mul_sum, correction_sum, mul_pow, pow_succ, pow_succ]
  ring

def extra : Side → ℝ → ℝ
  | .inner => fun _ => 1
  | .outer => id

theorem value_eq (b : Side) (s : Rate) (x : ℝ) (i j : Fin 20) :
    value ((system b s).a i j) x = extra b x * scalarPoly s (numForm b i j) x := by
  change scalarPoly s (fullA b i j) x = _
  cases b <;> simp only [fullA, extra, id, one_mul, delay_poly, pad_poly]

theorem act_eq (b : Side) (s : Rate) (x : ℝ) (q : Horizon.Jet) (i : Fin 20) :
    act (system b s) x (flatten q) i =
      extra b x * (-(flatten (generator b s q) i) * Arb.f b s (freqDen b*x) +
        freqDen b*x * flatten ((Horizon.poly (Arb.C b s) (freqDen b*x)) q) i) := by
  unfold act
  simp only [value_eq, mul_assoc (extra b x), ← mul_sum]
  simp only [num_poly, add_mul, sum_add_distrib, tail_sum]
  rw [← generator_eq, sum_mul]
  congr 2
  exact sum_congr rfl fun _ _ => mul_right_comm _ _ _

theorem speed_eq (b : Side) (t : J) (x : ℝ) (h : (freqDen b:ℝ)*x = t.val) :
    x^2 * freqDen b = extra b x * speed b t := by
  cases b <;> simp only [speed, ← h] <;> norm_num [freqDen,extra,PC3461.Evans.radius] <;> ring

theorem speed_pos (b : Side) (t : J) : 0 < speed b t := by
  cases b
  · exact mul_pos radius_pos (pow_pos t.property.1 _)
  · exact t.property.1

theorem collar_eq (b : Side) (s : Rate) (t : J) (x : ℝ)
    (h : (freqDen b:ℝ)*x = t.val) (q : Horizon.Jet) (i : Fin 20) :
    value (system b s).g x * (freqDen b *
      flatten ((1/speed b t) • Horizon.rhs (generator b s)
        (fun u => Arb.f b s u.val) (Arb.C b s) t q) i) =
      act (system b s) x (flatten q) i := by
  have hd : value (system b s).g x = x^2 * Arb.f b s t.val := by
    rw [← h]; exact denominator_eq _ _ _
  have hf : 0 < Arb.f b s t.val := zero_lt_one.trans_le (Arb.f_bound b s t.property.1.le)
  have he := speed_pos b t
  rw [act_eq, hd, h, mul_mul_mul_comm, speed_eq b t x h]
  simp only [Horizon.rhs, Horizon.divided, _root_.smul_apply, map_smul,
    map_add, map_neg, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  change _ * (_ * (_ * (_ + _ * (_ * flatten ((Horizon.poly (Arb.C b s) t.val) q) i)))) = _
  field_simp

#print axioms act_eq
#print axioms collar_eq
end PC3461.Evans.Pack
