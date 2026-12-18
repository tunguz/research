import ZeroStripSlope

/- The scalar normalization step in freeSlope. Once the second
column is excluded, use any center column P and a displacement k
in the second direction Q. The chosen center can be rounded. -/
set_option autoImplicit false
noncomputable section
namespace PC3461.Projection.Zero.Strip

structure Column where
  n : ℝ
  x : ℝ
  y : ℝ
  z : ℝ
  ell : ℝ

namespace Column
def add (P Q : Column) (k : ℝ) : Column :=
  ⟨P.n+k*Q.n,P.x+k*Q.x,P.y+k*Q.y,P.z+k*Q.z,P.ell+k*Q.ell⟩

def sz (P : Column) := size P.x P.y P.z

def margin (P : Column) (u : ℝ) := |P.n|-3*|u| *P.sz
def radius (P Q : Column) (u : ℝ) := (|P.n|+3*|u| *P.sz)/Q.margin u

theorem triangle (P Q : Column) (k : ℝ) :
    (P.add Q k).sz ≤ P.sz + |k| *Q.sz := by
  have side (p q m : ℝ) (hm : 0 < m) (hP : |p|/m ≤ P.sz) (hQ : |q|/m ≤ Q.sz) :
      |p+k*q|/m ≤ P.sz + |k| *Q.sz := by
    have t := abs_add_le p (k*q)
    rw [abs_mul] at t
    apply (div_le_iff₀ hm).mpr
    linarith only [t,(div_le_iff₀ hm).mp hP,mul_le_mul_of_nonneg_left
      ((div_le_iff₀ hm).mp hQ) (abs_nonneg k)]
  refine max_le ?_ (max_le ?_ ?_)
  · simpa only [add,div_one] using side P.x Q.x 1 (by norm_num)
      (by rw [div_one]; exact le_max_left ..) (by rw [div_one]; exact le_max_left ..)
  · exact side P.y Q.y 8 (by norm_num) (le_max_of_le_right (le_max_left ..))
      (le_max_of_le_right (le_max_left ..))
  · exact side P.z Q.z 20 (by norm_num) (le_max_of_le_right (le_max_right ..))
      (le_max_of_le_right (le_max_right ..))

theorem locate {P Q : Column} {u k : ℝ} (m : 0 < Q.margin u)
    (bound : |(P.add Q k).n| ≤ 3*|u| *(P.add Q k).sz) :
    |k| ≤ P.radius Q u := by
  apply (le_div_iff₀ m).mpr
  have c : 0 ≤ 3*|u| := by positivity
  have e : |k*Q.n| ≤ |(P.add Q k).n|+|P.n| := by
    convert abs_sub (P.add Q k).n P.n using 1
    simp [add]
  rw [abs_mul] at e
  unfold margin
  linarith only [bound,e,mul_le_mul_of_nonneg_left (P.triangle Q k) c]

end Column

namespace Segment
variable {T G a d h X Y Z W I D : ℝ → ℝ} {w₀ τ i L u k : ℝ} {P Q : Column}
variable (b : Segment T G a d h X Y Z W w₀)
include b

theorem admissible (initial : P = ⟨u*W w₀,X w₀,Y w₀,Z w₀,D w₀⟩) :
    |P.n| ≤ 3*|u| *P.sz := by
  rw [initial]
  simp only [Column.sz,abs_mul]
  linarith only [mul_le_mul_of_nonneg_left (b.mode le_rfl) (abs_nonneg u)]

theorem exclude_column (m : 0 < Q.margin u) : Q ≠ ⟨u*W w₀,X w₀,Y w₀,Z w₀,D w₀⟩ :=
  fun eq => (sub_pos.mp m).not_ge (b.admissible eq)

theorem free_slope (log : LogData T G X I D w₀ i L)
    (cap : T w₀ ≤ τ) (short : τ ≤ 1/25) (m : 0 < Q.margin u)
    (initial : P.add Q k = ⟨u*W w₀,X w₀,Y w₀,Z w₀,D w₀⟩)
    (test : ∀ r, |r| ≤ P.radius Q u →
      ∀ j, bound 4 (T w₀) ≤ j → j ≤ bound (-8) (T w₀) →
      residual τ (P.add Q r).sz < |(P.add Q r).ell - j*(P.add Q r).x|) : L ≠ 0 := by
  have p := test k (Column.locate m (b.admissible initial))
  rw [initial] at p
  exact b.slope_test log cap short p

end Segment

#print axioms Column.triangle
#print axioms Column.locate
#print axioms Segment.exclude_column
#print axioms Segment.free_slope
end PC3461.Projection.Zero.Strip
