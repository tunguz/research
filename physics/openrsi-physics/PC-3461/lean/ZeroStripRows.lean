import ZeroDirectBounds

/- Small-time sharpening of the direct return estimate for b ≥ 5. -/
set_option autoImplicit false
noncomputable section
namespace PC3461.Projection.Zero.Strip
open Direct (C H L alpha beta rx ry rz rw₀)

structure Box (t G a d h : ℝ) : Prop extends Direct.Box t G a d h where
  short : t ≤ 1/25

variable {t G a d h : ℝ}

theorem Box.lower (b : Box t G a d h) : 17/25 ≤ H t G := by
  unfold H C
  nlinarith only [b.short,mul_le_mul_of_nonneg_right b.warp.2 b.time.1]

theorem Box.rate (b : Box t G a d h) : 5/4 ≤ alpha t G h - |beta t G h|/3 := by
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

  have top : t*(120 + 30*h + h^2 + 4*t*h^2) ≤ 43/25 :=
    (mul_le_mul_of_nonneg_left htu ht).trans (by linarith only [b.short])
  have a₀ : 5/2 ≤ alpha t G h := by
    apply (le_div_iff₀ hH).mpr
    unfold H C
    have n := mul_nonneg ht hG
    linarith only [b.short,n,mul_le_mul_of_nonneg_left hgh ht]
  have b₀ : beta t G h ≤ 15/4 := by
    apply (div_le_iff₀ (pow_pos hH 2)).mpr
    nlinarith only [top,b.lower]
  linarith only [a₀,b₀]

def width (X Y Z : ℝ) := max (3*|X|) (max (3/8*|Y|) (3/20*|Z|))

variable {X Y Z W : ℝ}

theorem Box.expand (b : Box t G a d h) (e : width X Y Z < W) :
    5/4*W ≤ rw₀ t G h X W := by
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


set_option maxHeartbeats 1200000 in
theorem Box.bound (b : Box t G a d h) {M : ℝ}
    (hx : |X| ≤ M) (hy : |Y| ≤ 8*M) (hz : |Z| ≤ 20*M) (w : |W| ≤ 3*M) :
    |rx t G a X Y| ≤ 30*t*M ∧ |ry t G a d X Y Z| ≤ 240*t*M ∧
    |rz t G d h X Z W| ≤ 600*t*M := by
  have hH : 0 < H t G := by linarith only [b.lower]
  have ht := b.time.1
  have hm : 0 ≤ t*M := mul_nonneg ht ((abs_nonneg _).trans hx)
  have p : |-(t/H t G)| ≤ 25*t/17 := by
    rw [abs_neg,abs_of_nonneg (div_nonneg ht hH.le)]
    exact (div_le_iff₀ hH).mpr (by linarith only [mul_le_mul_of_nonneg_left b.lower ht])
  have q : |12*t/H t G| ≤ 12/17 := by
    rw [abs_of_nonneg (div_nonneg (by positivity) hH.le)]
    exact (div_le_iff₀ hH).mpr (by linarith only [b.short,b.lower])
  have g : |G| ≤ 1 := by rw [abs_of_nonneg b.warp.1]; exact b.warp.2
  have j : |12+h| ≤ 9 := abs_le.mpr (by constructor <;> linarith only [b.ratio.1,b.ratio.2])
  have c : |(6:ℝ)| ≤ 6 := by norm_num
  have bx := times p (plus hy (times (times q b.slope) hx))
  have by₀ := times p (plus (plus (plus (times b.C_abs hy)
    (times (times c b.slope) hx)) hz) (times (times q (plus (times b.C_abs b.slope) b.curve)) hx))
  have bz := times p (plus (plus (times b.L_abs hz) (times (plus (times j hx) (times g w))
    b.curve)) (times (times (times q b.L_abs) b.curve) hx))

  unfold rx ry rz
  exact ⟨by linarith only [bx,hm], by linarith only [by₀,hm], by linarith only [bz,hm]⟩

theorem Box.rows (b : Box t G a d h) (e : width X Y Z < W) :
    width (rx t G a X Y) (ry t G a d X Y Z) (rz t G d h X Z W) ≤ 6/5*W := by
  obtain ⟨ex,eyz⟩ := max_lt_iff.mp e
  obtain ⟨ey,ez⟩ := max_lt_iff.mp eyz
  have hw : 0 ≤ W := by linarith only [ex,abs_nonneg X]
  have hx : |X| ≤ W/3 := by linarith only [ex]
  have hy : |Y| ≤ 8*(W/3) := by linarith only [ey]
  have hz : |Z| ≤ 20*(W/3) := by linarith only [ez]
  have hw' : |W| ≤ 3*(W/3) := by rw [abs_of_nonneg hw]; linarith
  obtain ⟨bx,by₀,bz⟩ := b.bound hx hy hz hw'
  have ts := mul_le_mul_of_nonneg_right b.short hw
  unfold width
  exact max_le (by linarith only [bx,ts]) (max_le (by linarith only [by₀,ts]) (by linarith only [bz,ts]))

#print axioms Box.rate
#print axioms Box.bound
#print axioms Box.rows
end PC3461.Projection.Zero.Strip
