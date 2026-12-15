import EvansPacketReal

/-! From integer enclosures to a residual in the actual differential
equation. Each true coefficient lies within two units of its centre. -/
open Polynomial Finset Set
set_option autoImplicit false
set_option exponentiation.threshold 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
noncomputable section
namespace PC3461.Evans.Pack

def value (a : Vec) (x : ℝ) := ∑ k, a k * x^k.val

structure System where
  a : Coeff
  g : Vec
  gzero : g 0 = 0
  gone : g 1 = 0
  pos : ∀ x ∈ Ioc (0:ℝ) 1, 0 < value g x

def Close (a : Row) (A : Vec) := ∀ i, |S*A i - (a i:ℝ)| ≤ 2

structure Tracks (T : System) (a : Grid) (g : Row) : Prop where
  aok : ∀ i j, inputOK (a i j)
  gok : inputOK g
  mat : ∀ i j, Close (a i j) (T.a i j)
  den : Close g T.g

structure Window (c m : ℕ) : Prop where
  shift : c ≤ 3
  size : c+1 ≤ m
  cap : m ≤ 2^20

variable {g p : Row} {a : Grid} {T : System} {c m : ℕ} {A : Vec}

theorem Window.pos (h : Window c m) : 0 < m := lt_of_lt_of_le (Nat.succ_pos _) h.size

theorem Window.cost (h : Window c m) : Cost (C (m:ℝ)) (2^20) :=
  Cost.const_le (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast h.cap)

theorem Close.near (h : Close g A) (j : Fin 20) :
    |A j - point g j| ≤ 1/10^123 := by
  rw [point, ← mul_le_mul_iff_right₀ Spos,
    show ∀ x, S * |x| = |S*x| from fun x => by rw [abs_mul, abs_of_pos Spos],
    mul_sub, mul_div_cancel₀ _ Spos.ne']
  exact (h j).trans (by norm_num [S])

theorem Close.bound (h : Close g A) (hg : inputOK g) (j : Fin 20) :
    |A j| ≤ 5*10^9 := by
  have hb : |(g j:ℝ)| ≤ (offset:ℝ) := by exact_mod_cast hg j
  have hv := abs_le.mp (h j)
  rw [abs_le] at hb ⊢
  norm_num [offset] at hb
  unfold S at hv
  constructor <;> linarith

theorem Close.full (h : Close g A) (hg : inputOK g) (w : Window c m) :
    Cost (series A (localVar c m)) (10^11) :=
  (series_cost (localVar_cost w.size) (h.bound hg)).le (by norm_num)

theorem Close.cost (h : Close g A) (w : Window c m) :
    Cost (series A (localVar c m) - series (point g) (localVar c m)) (2/10^122) := by
  have he : ∀ z, series A z - series (point g) z = series (fun j => A j - point g j) z := by
    intro z
    simp only [series, map_sub, sub_mul, sum_sub_distrib]
  rw [he]
  exact (series_cost (localVar_cost w.size) h.near).le (by norm_num)

theorem discrepancy_delta (c m : ℕ) (A B : Coeff) (f g : Vec) (P : Curve) (i : Fin 20) :
    discrepancy c m A f P i - discrepancy c m B g P i =
      (∑ j, (series (A i j) (localVar c m) - series (B i j) (localVar c m)) * P j) -
        C (m:ℝ) * (series f (localVar c m) - series g (localVar c m)) * derivative (P i) := by
  simp only [discrepancy, mul_sub, sub_mul, sum_sub_distrib]
  abel

theorem Tracks.cost (h : Tracks T a g) (w : Window c m) (ht : check c m a g p) (i : Fin 20) :
    Cost (discrepancy c m T.a T.g (proposal p) i) (2/10^94) := by
  have h0 := integer_cost w.shift w.cap w.pos h.aok h.gok ht i
  let U := discrepancy c m (fun i j => point (a i j)) (point g) (proposal p) i
  rw [← sub_add_cancel (discrepancy c m T.a T.g (proposal p) i) U]
  unfold U
  rw [discrepancy_delta]
  have hm := Cost.twenty (fun j => ((h.mat i j).cost w).mul (proposal_bounds ht j).1)
  have hd := (w.cost.mul (h.den.cost w)).mul (proposal_bounds ht i).2
  exact ((hm.sub hd).add h0).le (by norm_num)

theorem discrepancy_add (c m : ℕ) (T : System) (P Q : Curve) (i : Fin 20) :
    discrepancy c m T.a T.g (P+Q) i =
      discrepancy c m T.a T.g P i + discrepancy c m T.a T.g Q i := by
  simp only [discrepancy, Pi.add_apply, map_add, mul_add, sum_add_distrib]
  abel

theorem Tracks.adjust (h : Tracks T a g) (w : Window c m) (ht : check c m a g p)
    {Q : Curve} (hq : ∀ i, Cost (Q i) (1/10^87))
    (hd : ∀ i, Cost (derivative (Q i)) (1/10^87)) (i : Fin 20) :
    Cost (discrepancy c m T.a T.g (proposal p+Q) i) (2/10^70) := by
  rw [discrepancy_add]
  have hc := Cost.twenty (fun j => ((h.mat i j).full (h.aok i j) w).mul (hq j))
  have he := (w.cost.mul (h.den.full h.gok w)).mul (hd i)
  exact ((h.cost w ht i).add (hc.sub he)).le (by norm_num)

#print axioms Tracks.cost
#print axioms Tracks.adjust
end PC3461.Evans.Pack
