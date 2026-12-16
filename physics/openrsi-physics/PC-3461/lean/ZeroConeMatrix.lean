import ZeroConeVertices
import Mathlib.Tactic.Linarith

/- Each fixed vector is tested on a product of four intervals
and the triangle with vertices (0,0), (1,0), (2,1). The parabola
(2t,t²), 0 ≤ t ≤ 1, lies in this triangle. -/
set_option autoImplicit false
noncomputable section
namespace PC3461.Projection.Zero.Cone

private theorem mix {x y w : ℝ} (lo : 0 ≤ w) (hi : w ≤ 1)
    (hx : 0 < x) (hy : 0 < y) : 0 < (1-w)*x + w*y := by
  rcases lo.eq_or_lt with h|h
  · rw [← h]
    simpa
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hi) hx.le) (mul_pos h hy)

private theorem line {f : ℤ → Bool} (P : ℝ → ℝ) (h : ends f = true)
    {w : ℝ} (bounds : 0 ≤ w ∧ w ≤ 1)
    (lin : P w = (1-w)*P 0 + w*P 1)
    (atEnd : ∀ j : ℤ, f j = true → 0 < P j) : 0 < P w := by
  have hpair := Bool.and_eq_true_iff.mp h
  rw [lin]
  apply mix bounds.1 bounds.2
  · simpa using atEnd 0 hpair.1
  · simpa using atEnd 1 hpair.2

private theorem triangle {f : ℤ → ℤ → Bool} (P : ℝ → ℝ → ℝ) (h : simplex f = true)
    {w : ℝ} (bounds : 0 ≤ w ∧ w ≤ 1)
    (bern : P (2*w) (w^2) = (1-w)*((1-w)*P 0 0 + w*P 1 0)
                              + w*((1-w)*P 1 0 + w*P 2 1))
    (atCorner : ∀ j k : ℤ, f j k = true → 0 < P j k) : 0 < P (2*w) (w^2) := by
  simp only [simplex, Bool.and_eq_true] at h
  have h0 : 0 < P 0 0 := by simpa using atCorner 0 0 h.1.1
  have h1 : 0 < P 1 0 := by simpa using atCorner 1 0 h.1.2
  have h2 : 0 < P 2 1 := by simpa using atCorner 2 1 h.2
  rw [bern]
  exact mix bounds.1 bounds.2 (mix bounds.1 bounds.2 h0 h1) (mix bounds.1 bounds.2 h1 h2)

set_option maxHeartbeats 3000000 in
theorem box {g a u v w : ℝ}
    (hg : 0 ≤ g ∧ g ≤ 1) (ha : 0 ≤ a ∧ a ≤ 1)
    (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1)
    (hw : 0 ≤ w ∧ w ≤ 1)
    (x y z s r : ℝ) (nz : Nonzero x y z s r) :
    0 < score g a u v (2*w) (w^2) x y z s r := by
  have h := checked
  unfold allVertices at h
  refine line (fun g => score g a u v (2*w) (w^2) x y z s r) h hg ?_ ?_
  · unfold score
    ring
  intro i hi
  refine line (fun a => score i a u v (2*w) (w^2) x y z s r) hi ha ?_ ?_
  · unfold score
    ring
  intro j hj
  refine line (fun u => score i j u v (2*w) (w^2) x y z s r) hj hu ?_ ?_
  · unfold score
    ring
  intro k hk
  refine line (fun v => score i j k v (2*w) (w^2) x y z s r) hk hv ?_ ?_
  · unfold score
    ring
  intro l hl
  refine triangle (fun p q => score i j k l p q x y z s r) hl hw ?_ ?_
  · unfold score
    ring
  intro p q hpq
  exact vertex_pos hpq x y z s r nz

def bilinear (x y z s r X Y Z S R : ℝ) :=
  c₁ x y z s r * X + c₂ x y z s r * Y + c₃ x y z s r * Z +
  c₄ x y z s r * S + c₅ x y z s r * R

def energy (x y z s r : ℝ) := bilinear x y z s r x y z s r

/-- Coordinates of D Z, with D = ∂(f/b)/∂Y and t = 1/b. -/
def row₁ (t A y z : ℝ) := t*y - A*t^2*z
def row₂ (t U y z s : ℝ) := -(1/2)*y - U*t^2*z + t*s
def row₃ (t G x z : ℝ) := -6*t*x + (1/2+(6*G-2)*t^2)*z
def row₄ (t G V x z s r : ℝ) := t*V*x - G*V*t^2*z - s + t*G*r
def row₅ (t U z s r : ℝ) := 10*U*t^2*z - 10*t*s + (3/2)*r

def rate (t G A U V x y z s r : ℝ) :=
  2 * bilinear x y z s r (row₁ t A y z) (row₂ t U y z s) (row₃ t G x z)
        (row₄ t G V x z s r) (row₅ t U z s r)

/- Zᵀ(DᵀC + CD − (14/25) C)Z > 0 for all nonzero Z on the full box. -/
set_option maxHeartbeats 1500000 in
theorem positive {t G A U V : ℝ} (ht : 0 ≤ t ∧ t ≤ 5/13)
    (hg : 3/5 ≤ G ∧ G ≤ 1) (ha : 0 ≤ A ∧ A ≤ 6/25)
    (hu : 0 ≤ U ∧ U ≤ 3/25) (hv : 0 ≤ V ∧ V ≤ 9/25)
    (x y z s r : ℝ) (nz : Nonzero x y z s r) :
    14/25 * energy x y z s r < rate t G A U V x y z s r := by
  have bd := box (g := (5*G-3)/2) (a := 25*A/6) (u := 25*U/3)
    (v := 25*V/9) (w := 13*t/5) (by constructor <;> linarith only [hg.1,hg.2])
    (by constructor <;> linarith only [ha.1,ha.2])
    (by constructor <;> linarith only [hu.1,hu.2])
    (by constructor <;> linarith only [hv.1,hv.2])
    (by constructor <;> linarith only [ht.1,ht.2]) x y z s r nz
  apply sub_pos.mp
  apply pos_of_mul_pos_right _ (show (0:ℝ) ≤ 8450 by norm_num)
  convert bd using 1
  unfold rate energy bilinear score row₁ row₂ row₃ row₄ row₅
  ring

#print axioms box
#print axioms positive
end PC3461.Projection.Zero.Cone
