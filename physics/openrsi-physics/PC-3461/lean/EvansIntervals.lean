import EvansExterior

/- Real interval arithmetic for composing exact propagator enclosures.
The arithmetic here uses the centres as real numbers. Widening after any
operation is permitted by the explicit containment test below. -/
open Matrix Set Finset
set_option autoImplicit false
noncomputable section
namespace PC3461.Evans

structure Enclosure (m n : ℕ) where
  mid : Matrix (Fin m) (Fin n) ℝ
  rad : Matrix (Fin m) (Fin n) ℝ

namespace Enclosure

variable {m n p : ℕ}

def Contains (a : Enclosure m n) (M : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∀ i j, |M i j - a.mid i j| ≤ a.rad i j

def Inside (a b : Enclosure m n) : Prop :=
  ∀ i j, a.rad i j + |a.mid i j - b.mid i j| ≤ b.rad i j

def point (M : Matrix (Fin m) (Fin n) ℝ) : Enclosure m n := ⟨M,0⟩

theorem point_contains (M : Matrix (Fin m) (Fin n) ℝ) : (point M).Contains M := by
  intro i j
  simp [point]

theorem widen {a b : Enclosure m n} {M : Matrix (Fin m) (Fin n) ℝ}
    (h : a.Contains M) (hab : a.Inside b) : b.Contains M := by
  intro i j
  exact (abs_sub_le _ (a.mid i j) _).trans ((add_le_add_left (h i j) _).trans (hab i j))

def mul (a : Enclosure m n) (b : Enclosure n p) : Enclosure m p where
  mid := a.mid * b.mid
  rad := Matrix.of fun i j => ∑ k, (a.rad i k * (|b.mid k j| + b.rad k j) +
    |a.mid i k| * b.rad k j)

private theorem scalar {x y c d r s : ℝ} (hx : |x-c| ≤ r) (hy : |y-d| ≤ s) :
    |x*y-c*d| ≤ r*(|d|+s)+|c| * s := by
  have h : |y| ≤ |d|+s := by
    calc
      _ = |d+(y-d)| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add_right hy _)
  rw [show x*y-c*d = (x-c)*y+c*(y-d) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul hx h (abs_nonneg _) ((abs_nonneg _).trans hx))
    (mul_le_mul_of_nonneg_left hy (abs_nonneg _))

theorem product {a : Enclosure m n} {b : Enclosure n p}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin n) (Fin p) ℝ}
    (ha : a.Contains A) (hb : b.Contains B) : (a.mul b).Contains (A * B) := by
  intro i j
  simp only [mul, Matrix.of_apply, Matrix.mul_apply, ← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => scalar (ha i k) (hb k j))

/-- A finite test on the computed centres and radii alone. -/
def Fits (a : Enclosure 20 5) (D : MatZ) (column : Fin 5 → Ix) : Prop :=
  ∀ i j, 10^40 * a.rad (retain i) j +
    |10^40 * a.mid (retain i) j - (D i (column j) : ℝ)| ≤ 2

theorem fits_bound {a : Enclosure 20 5} {M : Plane} {D : MatZ}
    {column : Fin 5 → Ix} (h : a.Contains M) (ht : a.Fits D column) (i j) :
    |10^40 * M (retain i) j - (D i (column j) : ℝ)| ≤ 2 := by
  refine (abs_sub_le _ (10^40 * a.mid (retain i) j) _).trans ?_
  rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<10^40)]
  exact (add_le_add_left (mul_le_mul_of_nonneg_left (h (retain i) j)
    (by norm_num : (0:ℝ)≤10^40)) _).trans (ht i j)

#print axioms widen
#print axioms product
#print axioms fits_bound
end Enclosure
end PC3461.Evans
