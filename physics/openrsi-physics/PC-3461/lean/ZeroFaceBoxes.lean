import ZeroFaceMatrix

/- The two boxes in §4 of zero_faces.md and the bound
12G ≤ b² + 4 coming from monotonicity of b. -/
set_option autoImplicit false
noncomputable section
namespace PC3461.Projection.Zero.Face

inductive Band where
  | first
  | second

namespace Band

def matrix : Band → Form
  | first => C
  | second => E

def gmin : Band → ℝ
  | first => 3/5
  | second => 4/5

def bmin : Band → ℝ
  | first => 9/4
  | second => 5/2

def amax : Band → ℝ
  | first => 6/25
  | second => 7/50

def umax : Band → ℝ
  | first => 9/50
  | second => 1/10

end Band

structure Box (B : Band) (G A b U V : ℝ) : Prop where
  g : B.gmin ≤ G ∧ G ≤ 1
  a : 0 ≤ A ∧ A ≤ B.amax
  left : B.bmin ≤ b
  u : 0 ≤ U ∧ U ≤ B.umax
  v : 0 ≤ V ∧ V ≤ 3*B.umax
  warp : 12*G ≤ b^2+4

variable {G A b U V : ℝ}

private theorem warp_bound {l r : ℝ} (hl : 0 < l) (hb : 0 < b)
    (left : l ≤ 450*(1/b)) (warp : 12*G ≤ b^2+4)
    (up : 100*((450/l)^2+4) ≤ 12*r) : 100*G ≤ r := by
  have hb' : b ≤ 450/l := by
    rw [← mul_div_assoc, mul_one] at left
    exact (le_div_iff₀ hl).mpr (by rw [mul_comm]; exact (le_div_iff₀ hb).mp left)
  have sq : b*b ≤ (450/l)*(450/l) := mul_self_le_mul_self hb.le hb'
  linarith only [warp,up,sq]

set_option maxHeartbeats 1800000 in
theorem positiveC (box : Box .first G A b U V)
    (x y z s r w : ℝ) (nz : Nonzero x y z s r w) :
    14/25 * energy C x y z s r w < rate C (1/b) G A U V x y z s r w := by
  rcases box with ⟨⟨gl,gu⟩,⟨al,au⟩,bm,⟨ul,uu⟩,⟨vl,vu⟩,warp⟩
  simp only [Band.gmin, Band.amax, Band.bmin, Band.umax] at gl au bm uu vu
  have hb : 0 < b := by linarith only [bm]
  have hl : 0 ≤ 450*(1/b) := by positivity
  have last : 450*(1/b) ≤ 200 := by
    rw [← mul_div_assoc, mul_one, div_le_iff₀ hb]
    linarith only [bm]
  have checks := checkedC
  simp only [tilesC, Bool.and_eq_true] at checks
  rcases checks with ⟨⟨⟨⟨t0,t1⟩,t2⟩,t3⟩,t4⟩
  rcases le_total (450*(1/b)) 174 with hi0|lo1
  · refine tile_growth t0 (by norm_num) ?_ ?_ ?_ ?_ ?_ x y z s r w nz
    · norm_num
      constructor <;> linarith only [gl,gu]
    · norm_num
      constructor <;> linarith only [al,au]
    · norm_num
      constructor <;> linarith only [ul,uu]
    · norm_num
      constructor <;> linarith only [vl,vu]
    · push_cast
      exact ⟨hl, hi0⟩
  rcases le_total (450*(1/b)) 185 with hi1|lo2
  · refine tile_growth t1 (by norm_num) ?_ ?_ ?_ ?_ ?_ x y z s r w nz
    · norm_num
      exact ⟨by linarith only [gl], warp_bound (by norm_num) hb lo1 warp (by norm_num)⟩
    · norm_num
      constructor <;> linarith only [al,au]
    · norm_num
      constructor <;> linarith only [ul,uu]
    · norm_num
      constructor <;> linarith only [vl,vu]
    · push_cast
      exact ⟨lo1, hi1⟩
  rcases le_total (450*(1/b)) 194 with hi2|lo3
  · refine tile_growth t2 (by norm_num) ?_ ?_ ?_ ?_ ?_ x y z s r w nz
    · norm_num
      exact ⟨by linarith only [gl], warp_bound (by norm_num) hb lo2 warp (by norm_num)⟩
    · norm_num
      constructor <;> linarith only [al,au]
    · norm_num
      constructor <;> linarith only [ul,uu]
    · norm_num
      constructor <;> linarith only [vl,vu]
    · push_cast
      exact ⟨lo2, hi2⟩
  rcases le_total (450*(1/b)) 199 with hi3|lo4
  · refine tile_growth t3 (by norm_num) ?_ ?_ ?_ ?_ ?_ x y z s r w nz
    · norm_num
      exact ⟨by linarith only [gl], warp_bound (by norm_num) hb lo3 warp (by norm_num)⟩
    · norm_num
      constructor <;> linarith only [al,au]
    · norm_num
      constructor <;> linarith only [ul,uu]
    · norm_num
      constructor <;> linarith only [vl,vu]
    · push_cast
      exact ⟨lo3, hi3⟩
  refine tile_growth t4 (by norm_num) ?_ ?_ ?_ ?_ ?_ x y z s r w nz
  · norm_num
    exact ⟨by linarith only [gl], warp_bound (by norm_num) hb lo4 warp (by norm_num)⟩
  · norm_num
    constructor <;> linarith only [al,au]
  · norm_num
    constructor <;> linarith only [ul,uu]
  · norm_num
    constructor <;> linarith only [vl,vu]
  · push_cast
    exact ⟨lo4, last⟩

set_option maxHeartbeats 1800000 in
theorem positiveE (box : Box .second G A b U V)
    (x y z s r w : ℝ) (nz : Nonzero x y z s r w) :
    14/25 * energy E x y z s r w < rate E (1/b) G A U V x y z s r w := by
  rcases box with ⟨⟨gl,gu⟩,⟨al,au⟩,bm,⟨ul,uu⟩,⟨vl,vu⟩,warp⟩
  simp only [Band.gmin, Band.amax, Band.bmin, Band.umax] at gl au bm uu vu
  have hb : 0 < b := by linarith only [bm]
  have hl : 0 ≤ 450*(1/b) := by positivity
  have last : 450*(1/b) ≤ 180 := by
    rw [← mul_div_assoc, mul_one, div_le_iff₀ hb]
    linarith only [bm]
  have checks := checkedE
  simp only [tilesE, Bool.and_eq_true] at checks
  rcases checks with ⟨t0,t1⟩
  rcases le_total (450*(1/b)) 176 with hi0|lo1
  · refine tile_growth t0 (by norm_num) ?_ ?_ ?_ ?_ ?_ x y z s r w nz
    · norm_num
      constructor <;> linarith only [gl,gu]
    · norm_num
      constructor <;> linarith only [al,au]
    · norm_num
      constructor <;> linarith only [ul,uu]
    · norm_num
      constructor <;> linarith only [vl,vu]
    · push_cast
      exact ⟨hl, hi0⟩
  refine tile_growth t1 (by norm_num) ?_ ?_ ?_ ?_ ?_ x y z s r w nz
  · norm_num
    exact ⟨by linarith only [gl], warp_bound (by norm_num) hb lo1 warp (by norm_num)⟩
  · norm_num
    constructor <;> linarith only [al,au]
  · norm_num
    constructor <;> linarith only [ul,uu]
  · norm_num
    constructor <;> linarith only [vl,vu]
  · push_cast
    exact ⟨lo1, last⟩


theorem Box.positive {B : Band} (box : Box B G A b U V)
    (x y z s r w : ℝ) (nz : Nonzero x y z s r w) :
    14/25 * energy B.matrix x y z s r w <
      rate B.matrix (1/b) G A U V x y z s r w := by
  cases B
  · exact positiveC box x y z s r w nz
  · exact positiveE box x y z s r w nz

#print axioms positiveC
#print axioms positiveE
#print axioms Box.positive
end PC3461.Projection.Zero.Face
