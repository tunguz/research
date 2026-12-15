import EvansGridLaunch
import EvansBarrier

/-! At the junction undo the diagonal change of basis, and undo the
velocity scaling on the inner side. Compare the resulting columns to
the integers used by the determinant proof. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096
noncomputable section
namespace PC3461.Evans.Pack

def weights : Side → Fin 10 → ℤ
  | .inner => ![4,8,2,2,16,4,4,1,1,1]
  | .outer => ![4,4,2,2,4,2,2,1,1,1]

def unit (b : Side) (i : Fin 10) : Form := ⟨4,[(weights b i,0)]⟩

def multiplier (b : Side) : Fin 20 → Form :=
  Fin.append (unit b) (fun i => match b with
    | .inner => ⟨4,[(weights b i,0),(weights b i,2)]⟩
    | .outer => unit b i)

def scale (b : Side) (s : Rate) (i : Fin 20) : ℝ := (multiplier b i).eval s

def put (b : Side) (s : Rate) (r : Vec) : Vec := fun i => scale b s i * r i

theorem scale_top (b : Side) (s : Rate) (i : Fin 10) :
    scale b s (Fin.castAdd 10 i) = (weights b i : ℝ)/4 := by
  simp [scale, multiplier, Fin.append_left, unit, Form.eval, evaluate, Arb.mono]

theorem scale_inner (s : Rate) (i : Fin 10) :
    scale .inner s (Fin.natAdd 10 i) = (weights .inner i : ℝ)/4 * (1 + k s) := by
  rw [scale, multiplier, Fin.append_right]
  simp [Form.eval, evaluate, Arb.mono]
  ring

theorem scale_outer (s : Rate) (i : Fin 10) :
    scale .outer s (Fin.natAdd 10 i) = (weights .outer i : ℝ)/4 := by
  rw [scale, multiplier, Fin.append_right]
  simp [unit, Form.eval, evaluate, Arb.mono]

theorem scale_bound (b : Side) (s : Rate) (i : Fin 20) : |scale b s i| ≤ 8 := by
  have hw (d : Side) (j : Fin 10) : 1 ≤ (weights d j:ℝ) ∧ (weights d j:ℝ) ≤ 16 := by
    exact_mod_cast (show ∀ d : Side, ∀ j : Fin 10, 1 ≤ weights d j ∧ weights d j ≤ 16
      from by intro d; cases d <;> decide) d j
  rw [abs_le]
  induction i using Fin.addCases (m := 10) (n := 10) with
  | left j => rw [scale_top]; constructor <;> linarith [hw b j]
  | right j =>
    cases b with
    | outer => rw [scale_outer]; constructor <;> linarith [hw .outer j]
    | inner =>
      rw [scale_inner]
      obtain ⟨ha,hb⟩ := hw .inner j
      have ⟨hc,hd⟩ := Arb.k_bounds s
      constructor <;> nlinarith

def lastForm (p : Form) (q : ℤ) : Form :=
  ⟨unitScale^2*p.den,times (2*10^40*q) p.row⟩

theorem lastForm_eq (p : Form) (q : ℤ) (s : Rate) :
    S * (lastForm p q).eval s = 2*(10^40*(p.eval s*(q/S))) := by
  have hs : (unitScale:ℝ) = S := by norm_num [unitScale,S]
  simp only [lastForm, Form.eval, evaluate_times, Int.cast_mul, Int.cast_pow,
    Int.cast_ofNat, Nat.cast_mul, Nat.cast_pow, hs]
  have hp := Spos
  rw [← div_div_eq_mul_div, ← mul_div_assoc]
  field_simp


def slot : Side → Fin 5 → Ix
  | .inner => Xcol
  | .outer => Ycol

def LastTest (b : Side) (f : Sample) (r : Values) (z : MatZ) : Prop :=
  ∀ i j, (lastForm (multiplier b (retain i)) (r j (retain i))).ok f (2*z i (slot b j))
instance (b : Side) (f : Sample) (r : Values) (z : MatZ) : Decidable (LastTest b f r z) := by
  unfold LastTest
  infer_instance

abbrev Column (b : Side) (s : Rate) (j : Fin 5) :=
  Trace (system b s) (initial b s j)

def Measured (b : Side) (s : Rate) (z : MatZ) : Prop :=
  ∀ (j : Fin 5) (Y : Column b s j) (i : Ix),
    |10^40 * put b s (Y.y 1) (retain i) - z i (slot b j)| ≤ 2

theorem measured {b : Side} {s : Rate} {f : Sample} {l r : Values} {z : MatZ}
    {a : Grid} {g : Row} {d : ℕ} (hf : Accurate f s) (h : Tracks (system b s) a g)
    (ht : Walk a g l d 1 r) (hd : d ≤ 18) (D : Fence (system b s))
    (hl : FirstTest b f l) (hr : LastTest b f r z) : Measured b s z := by
  intro j Y i
  have hm := ht.terminal hd h (launch_ok _ _ _) (first_close hf hl j) Y D (retain i)
  have he := hf.sound (hr i j)
  rw [lastForm_eq, Int.cast_mul, Int.cast_ofNat] at he
  change |2*(10^40*(scale b s (retain i)*point (r j) (retain i))) - 2*↑(z i (slot b j))| ≤ 2 at he
  have hc := mul_le_mul (scale_bound b s (retain i)) hm (abs_nonneg _) (by norm_num)
  rw [← abs_mul, mul_sub, abs_le] at hc
  rw [abs_le] at he
  unfold put
  rw [abs_le]
  constructor <;> linarith

#print axioms scale_bound
#print axioms measured
end PC3461.Evans.Pack
