import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/- Direct return test from zero_interval.md. The independent variable
is now −log t with t = b⁻². Lowercase h denotes the mode ratio.
Capital X,Y,Z,W denote the variations of G,a,d,h respectively. -/
set_option autoImplicit false
noncomputable section
namespace PC3461.Projection.Zero.Direct

def C (G : ℝ) := 6*G - 2
def H (t G : ℝ) := 1 - 2*C G*t
def L (G h : ℝ) := 2*C G + G*h
def alpha (t G h : ℝ) := (3 - t*C G + 2*t*G*h)/H t G
def beta (t G h : ℝ) := t*(120 + 30*h + h^2 + 4*t*h^2) / H t G ^ 2

structure Box (t G a d h : ℝ) : Prop where
  time : 0 ≤ t ∧ t ≤ 1/16
  warp : 0 ≤ G ∧ G ≤ 1
  slope : |a| ≤ 9/2
  curve : |d| ≤ 6
  ratio : -4 ≤ h ∧ h ≤ -3

variable {t G a d h : ℝ}

theorem Box.H_lower (b : Box t G a d h) : 1/2 ≤ H t G := by
  unfold H C
  nlinarith only [b.time.2,mul_le_mul_of_nonneg_right b.warp.2 b.time.1]

theorem Box.C_abs (b : Box t G a d h) : |C G| ≤ 4 := by
  unfold C
  apply abs_le.mpr
  constructor <;> linarith only [b.warp.1,b.warp.2]

theorem Box.L_abs (b : Box t G a d h) : |L G h| ≤ 5 := by
  unfold L C
  apply abs_le.mpr
  constructor <;> linarith only [b.warp.1,b.warp.2,
    mul_le_mul_of_nonneg_left b.ratio.1 b.warp.1, mul_le_mul_of_nonneg_left b.ratio.2 b.warp.1]

theorem Box.rate (b : Box t G a d h) : 2 ≤ alpha t G h - |beta t G h|/12 := by
  have hH : 0 < H t G := by linarith only [b.H_lower]
  have hG := b.warp.1
  have ht := b.time.1
  have hgh := mul_le_mul_of_nonneg_left b.ratio.1 hG
  have htp : 0 ≤ 120 + 30*h + h^2 + 4*t*h^2 := by
    have y := mul_nonneg ht (sq_nonneg h)
    linarith only [b.ratio.1,sq_nonneg h,y]
  have htu : 120 + 30*h + h^2 + 4*t*h^2 ≤ 43 := by
    have y := mul_le_mul_of_nonneg_right b.time.2 (sq_nonneg h)
    have z := mul_nonneg (sub_nonneg.mpr b.ratio.1) (sub_nonneg.mpr b.ratio.2)
    linarith only [y,z,b.ratio.2]
  have b0 : 0 ≤ beta t G h :=
    div_nonneg (mul_nonneg ht htp) (sq_nonneg _)
  rw [abs_of_nonneg b0]
  have top : t*(120 + 30*h + h^2 + 4*t*h^2) ≤ 43/16 :=
    (mul_le_mul_of_nonneg_left htu ht).trans (by linarith only [b.time.2])
  rcases le_total G (1/2) with lo|lo
  · have H' : 7/8 ≤ H t G := by
      unfold H C
      linarith only [b.time.2,mul_le_mul_of_nonneg_left lo ht]
    have a₀ : 5/2 ≤ alpha t G h := by
      apply (le_div_iff₀ hH).mpr
      unfold H C
      have n := mul_nonneg ht hG
      linarith only [b.time.2,n,mul_le_mul_of_nonneg_left hgh ht]
    have b₀ : beta t G h ≤ 6 := by
      apply (div_le_iff₀ (pow_pos hH 2)).mpr
      nlinarith only [top,H']
    linarith only [a₀,b₀]
  · have a₀ : 3 ≤ alpha t G h := by
      apply (le_div_iff₀ hH).mpr
      unfold H C
      have n : 0 ≤ 5*(6*G-2) + 2*G*h := by linarith only [lo,hgh]
      linarith only [mul_nonneg ht n]
    have b₀ : beta t G h ≤ 12 := by
      apply (div_le_iff₀ (pow_pos hH 2)).mpr
      nlinarith only [top,b.H_lower]
    linarith only [a₀,b₀]

def width (X Y Z : ℝ) := max (12*|X|) (max (3/2*|Y|) (3/5*|Z|))

def rx (t G a X Y : ℝ) := -(t/H t G)*(Y + (12*t/H t G)*a*X)
def ry (t G a d X Y Z : ℝ) :=
  -(t/H t G)*(C G*Y + 6*a*X + Z + (12*t/H t G)*(C G*a + d)*X)
def rz (t G d h X Z W : ℝ) :=
  -(t/H t G)*(L G h*Z + ((12+h)*X + G*W)*d + (12*t/H t G)*L G h*d*X)
def rw₀ (t G h X W : ℝ) := alpha t G h*W + beta t G h*X

variable {X Y Z W : ℝ}

theorem Box.expand (b : Box t G a d h) (e : width X Y Z < W) :
    2*W ≤ rw₀ t G h X W := by
  have eX := (max_lt_iff.mp e).1
  have wp : 0 ≤ W := by linarith only [abs_nonneg X,eX]
  have m := mul_le_mul_of_nonneg_left eX.le (abs_nonneg (beta t G h))
  have n := neg_abs_le (beta t G h * X)
  rw [abs_mul] at n
  unfold rw₀
  linarith only [mul_le_mul_of_nonneg_right b.rate wp,m,n]


private theorem times {x y a b : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) :
    |x*y| ≤ a*b := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

private theorem plus {x y a b : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) :
    |x+y| ≤ a+b := (abs_add_le x y).trans (add_le_add hx hy)

set_option maxHeartbeats 1000000 in
theorem Box.rows (b : Box t G a d h) (e : width X Y Z < W) :
    width (rx t G a X Y) (ry t G a d X Y Z) (rz t G d h X Z W) ≤ 37/20*W := by
  obtain ⟨ex,eyz⟩ := max_lt_iff.mp e
  obtain ⟨ey,ez⟩ := max_lt_iff.mp eyz
  have hw : 0 ≤ W := by linarith only [ex,abs_nonneg X]
  have hx : |X| ≤ W/12 := by linarith only [ex]
  have hy : |Y| ≤ 8*(W/12) := by linarith only [ey]
  have hz : |Z| ≤ 20*(W/12) := by linarith only [ez]
  have hH : 0 < H t G := by linarith only [b.H_lower]
  have ht := b.time.1
  have p : |-(t/H t G)| ≤ 1/8 := by
    rw [abs_neg,abs_of_nonneg (div_nonneg ht hH.le)]
    exact (div_le_iff₀ hH).mpr (by linarith only [b.time.2,b.H_lower])
  have q : |12*t/H t G| ≤ 3/2 := by
    rw [abs_of_nonneg (div_nonneg (by positivity) hH.le)]
    exact (div_le_iff₀ hH).mpr (by linarith only [b.time.2,b.H_lower])
  have g : |G| ≤ 1 := by rw [abs_of_nonneg b.warp.1]; exact b.warp.2
  have j : |12+h| ≤ 9 := abs_le.mpr (by constructor <;> linarith only [b.ratio.1,b.ratio.2])
  have c : |(6:ℝ)| ≤ 6 := by norm_num
  have w : |W| ≤ W := (abs_of_nonneg hw).le
  have bx := times p (plus hy (times (times q b.slope) hx))
  have by₀ := times p (plus (plus (plus (times b.C_abs hy)
    (times (times c b.slope) hx)) hz) (times (times q (plus (times b.C_abs b.slope) b.curve)) hx))
  have bz := times p (plus (plus (times b.L_abs hz) (times (plus (times j hx) (times g w))
    b.curve)) (times (times (times q b.L_abs) b.curve) hx))
  unfold width rx ry rz
  refine max_le ?_ (max_le ?_ ?_)
  · linarith only [bx,hw]
  · linarith only [by₀,hw]
  · linarith only [bz,hw]

#print axioms Box.rows

#print axioms Box.rate
#print axioms Box.expand
end PC3461.Projection.Zero.Direct
