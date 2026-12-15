import EvansGrid

/-! The global scaled equations extend the coefficient tables on the
two singular collars, after undoing the local change of variable. -/
open Finset Set
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
noncomputable section
namespace PC3461.Evans.Pack

theorem freq_pos (b : Side) : 0 < (freqDen b : ℝ) := by cases b <;> norm_num [freqDen]

theorem d_eq (j : ℕ) : (baseNat j : ℝ) = Arb.d j := by
  unfold baseNat Arb.d
  split <;> simp

theorem denForm_eq (b : Side) (s : Rate) (l : Fin 18) :
    (denForm b l).eval s = Arb.den b s l * (freqDen b:ℝ)^l.val := by
  have hr : PC3461.Evans.radius * 125000 = 1 := by norm_num [PC3461.Evans.radius]
  have ho : (1:ℝ)/16 * 16 = 1 := by norm_num
  have hi : (earlier l.val : ℝ) = if l.val = 0 then 0 else Arb.d (l.val-1) := by
    unfold earlier
    split <;> simp [d_eq]
  have he : (reverseBase l.val : ℝ) = if l.val ≤ 15 then Arb.d (15-l.val) else 0 := by
    unfold reverseBase
    split <;> simp [d_eq]
  cases b with
  | inner =>
    simp only [denForm, Form.eval, evaluate, Arb.den, freqDen, Arb.mono, Int.cast_natCast,
      d_eq, hi, Nat.cast_ofNat]
    change (Arb.d l.val * 1 + (ite (l.val = 0) 0 (Arb.d (l.val-1)) * (1/k s) + 0)) / Arb.d 0 = _
    rw [div_mul_eq_mul_div, mul_right_comm _ _ ((125000:ℝ)^l.val), ← mul_pow,hr,one_pow,one_mul]
    split <;> ring
  | outer =>
    simp only [denForm, Form.eval, evaluate, Arb.den, freqDen, Arb.mono, Int.cast_natCast,
      d_eq, he, Nat.cast_ofNat]
    rw [div_mul_eq_mul_div, mul_right_comm _ _ ((16:ℝ)^l.val), ← mul_pow,ho,one_pow,one_mul]
    simp

def leading (b : Side) (s : Rate) (i j : Fin 20) : ℝ :=
  (leadingNum b i j : ℝ) * (match b with | .inner => k s / 5130 | .outer => 1)

theorem headForm_eq (b : Side) (s : Rate) (i j : Fin 20) (l : Fin 18) :
    (headForm b i j l).eval s = leading b s i j * (denForm b l).eval s := by
  cases b with
  | inner =>
    rw [headForm, Form.scale_eval]
    have hd : (baseNat 0:ℝ) ≠ 0 := by norm_num [baseNat, Arb.base]
    have hk := k_pos s
    simp [leading, denForm, Form.eval, evaluate, Arb.mono]
    field_simp
  | outer => simp [headForm, Form.scale_eval, leading]

def scalarPoly {n : ℕ} (s : Rate) (a : Fin n → Form) (x : ℝ) : ℝ :=
  ∑ k, (a k).eval s * x^k.val

theorem delay_poly {n : ℕ} (s : Rate) (a : Fin n → Form) (x : ℝ) :
    scalarPoly s (Fin.cons Form.zero a) x = x * scalarPoly s a x := by
  rw [scalarPoly, Fin.sum_univ_succ, scalarPoly, mul_sum]
  simp only [Fin.cons_zero, Form.zero_eval, zero_mul, zero_add, Fin.cons_succ, Fin.val_succ]
  exact sum_congr rfl fun i _ => by rw [pow_succ]; ring

theorem pad_poly {n : ℕ} (s : Rate) (a : Fin n → Form) (x : ℝ) :
    scalarPoly s (Fin.snoc a Form.zero) x = scalarPoly s a x := by
  rw [scalarPoly, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_last, Form.zero_eval, zero_mul, add_zero, Fin.snoc_castSucc,
    Fin.val_castSucc, scalarPoly]

theorem den_poly (b : Side) (s : Rate) (x : ℝ) :
    scalarPoly s (denForm b) x = Arb.f b s (freqDen b*x) := by
  simp only [scalarPoly, denForm_eq, Arb.f, Horizon.poly, smul_eq_mul, mul_pow]
  exact sum_congr rfl fun i _ => by ring

theorem denominator_eq (b : Side) (s : Rate) (x : ℝ) :
    value (fun l => (fullG b l).eval s) x = x^2 * Arb.f b s (freqDen b * x) := by
  change scalarPoly s (fullG b) x = _
  rw [fullG, delay_poly, delay_poly, den_poly, sq, mul_assoc]

def system (b : Side) (s : Rate) : System where
  a i j l := (fullA b i j l).eval s
  g l := (fullG b l).eval s
  gzero := Form.zero_eval _
  gone := Form.zero_eval _
  pos x hx := by
    rw [denominator_eq]
    exact mul_pos (pow_pos hx.1 _) (zero_lt_one.trans_le
      (Arb.f_bound b s (mul_pos (freq_pos b) hx.1).le))

theorem tracked {b : Side} {s : Rate} {f : Sample} {a : Grid} {g : Row}
    (hw : Accurate f s) (hc : inputOK g ∧ ∀ i j, inputOK (a i j)) (ht : GridTest b f a g) :
    Tracks (system b s) a g :=
  ⟨hc.2,hc.1,fun i j k => hw.sound (ht.2 i j k),fun k => hw.sound (ht.1 k)⟩

#print axioms denForm_eq
#print axioms headForm_eq
#print axioms denominator_eq
#print axioms tracked
end PC3461.Evans.Pack
