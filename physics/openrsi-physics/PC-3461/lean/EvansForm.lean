import EvansPacketSystem
import EvansArbFamily

/-! Rational linear forms in the six frequency monomials used by the
singular systems. Integer tests control the effect of rounding the
monomials as well as rounding each resulting coefficient. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 4096
noncomputable section
namespace PC3461.Evans.Pack

abbrev Terms := List (ℤ × Fin 6)
abbrev Sample := Fin 6 → ℤ

structure Form where
  den : ℕ
  row : Terms

def evaluate (s : Rate) : Terms → ℝ
  | [] => 0
  | (u,i) :: z => (u:ℝ) * Arb.mono s i + evaluate s z

def total (f : Sample) : Terms → ℤ
  | [] => 0
  | (u,i) :: z => u * f i + total f z

def uncertainty : Terms → ℤ
  | [] => 0
  | (u,_) :: z => |u| + uncertainty z

def precisionScale : ℕ := 10^180

def Accurate (f : Sample) (s : Rate) : Prop :=
  ∀ j, |(precisionScale:ℝ) * Arb.mono s j - f j| ≤ 1

def Form.eval (p : Form) (s : Rate) := evaluate s p.row / p.den

def Form.ok (p : Form) (f : Sample) (q : ℤ) : Prop :=
  0 < p.den ∧
  |(unitScale:ℤ)*total f p.row - q*(precisionScale:ℤ)*p.den| +
    (unitScale:ℤ)*uncertainty p.row ≤ 2*(precisionScale:ℤ)*p.den

instance (p : Form) (f : Sample) (q : ℤ) : Decidable (p.ok f q) := by
  unfold Form.ok
  infer_instance

variable {f : Sample} {s : Rate}

theorem Accurate.bound (h : Accurate f s) (z : Terms) :
    |(precisionScale:ℝ) * evaluate s z - total f z| ≤ (uncertainty z : ℝ) := by
  induction z with
  | nil => simp [evaluate, total, uncertainty]
  | cons a z ih =>
    obtain ⟨u,i⟩ := a
    rw [evaluate, total, uncertainty, Int.cast_add, Int.cast_add, Int.cast_mul, Int.cast_abs,
      mul_add, mul_left_comm (precisionScale:ℝ), add_sub_add_comm, ← mul_sub]
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (h i)) ih

theorem Accurate.sound (h : Accurate f s) {p : Form} {q : ℤ} (hp : p.ok f q) :
    |S * p.eval s - q| ≤ 2 := by
  have hb := h.bound p.row
  have ht := (Int.cast_le (R := ℝ)).mpr hp.2
  have hs : (unitScale:ℝ) = S := by norm_num [unitScale,S]
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, Int.cast_abs,
    Int.cast_sub, hs] at ht
  have hd : 0 < (p.den:ℝ) := by exact_mod_cast hp.1
  have hv : 0 < (precisionScale:ℝ) := by unfold precisionScale; positivity
  apply (mul_le_mul_iff_right₀ (mul_pos hv hd)).mp
  rw [show ∀ y : ℝ, (precisionScale:ℝ)*p.den * |y| =
    |(precisionScale:ℝ)*p.den*y| from fun y => by rw [abs_mul, abs_of_pos (mul_pos hv hd)]]
  have he : (precisionScale:ℝ)*p.den*(S*p.eval s - ↑q) =
      (S*↑(total f p.row)-q*(precisionScale:ℝ)*p.den) +
      S*((precisionScale:ℝ)*evaluate s p.row - total f p.row) := by
    rw [Form.eval]
    field_simp
    ring
  rw [he]
  apply (abs_add_le _ _).trans
  rw [abs_mul S, abs_of_pos Spos, mul_comm ((precisionScale:ℝ)*p.den), ← mul_assoc 2]
  exact (add_le_add_right (mul_le_mul_of_nonneg_left hb Spos.le) _).trans ht

def times (q : ℤ) (z : Terms) : Terms := z.map (fun a => (q*a.1,a.2))

theorem evaluate_times (s : Rate) (q : ℤ) (z : Terms) :
    evaluate s (times q z) = (q:ℝ) * evaluate s z := by
  induction z with
  | nil => simp [times, evaluate]
  | cons a z ih =>
    obtain ⟨v,j⟩ := a
    simp only [times, List.map_cons, evaluate, Int.cast_mul, mul_add, mul_assoc] at *
    rw [ih]

theorem evaluate_append (s : Rate) (u v : Terms) :
    evaluate s (u++v) = evaluate s u + evaluate s v := by
  induction u with
  | nil => simp [evaluate]
  | cons a z ih =>
    obtain ⟨q,j⟩ := a
    rw [List.cons_append, evaluate, ih, evaluate, add_assoc]

def Form.scale (p : Form) (q : ℤ) : Form := ⟨p.den,times q p.row⟩
def Form.plus (p q : Form) : Form :=
  ⟨p.den*q.den,times q.den p.row ++ times p.den q.row⟩
def Form.zero : Form := ⟨1,[]⟩

theorem Form.scale_eval (p : Form) (q : ℤ) (s : Rate) :
    (p.scale q).eval s = (q:ℝ)*p.eval s := by
  simp [eval, scale, evaluate_times, mul_div_assoc]

theorem Form.plus_eval {p q : Form} (hp : 0 < p.den) (hq : 0 < q.den) (s : Rate) :
    (p.plus q).eval s = p.eval s + q.eval s := by
  have hp' : 0 < (p.den:ℝ) := by exact_mod_cast hp
  have hq' : 0 < (q.den:ℝ) := by exact_mod_cast hq
  simp only [eval, plus, evaluate_append, evaluate_times, Int.cast_natCast, Nat.cast_mul]
  field_simp

theorem Form.zero_eval (s : Rate) : Form.zero.eval s = 0 := by simp [eval, zero, evaluate]

#print axioms Accurate.sound
#print axioms Form.plus_eval
end PC3461.Evans.Pack
