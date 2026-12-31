import Turns.PressureResidues
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.ReduceModChar

/-!
# Second-scale residues of a uniform rule with a common eigenvalue

The equations use the characteristic-three residue field with no assumption
on its size.  Here D and E represent ux and ub, R represents r², and i is
the mixed trace. The finite principal rows are inputs, the pressure side is
computed in Lean. Polynomial combinations below replace the two Gröbner
basis calculations of the manuscript.
-/

namespace Turns.Reversal.Shared
variable {K : Type*} [Field K]

set_option maxHeartbeats 4000000

def v4 (D _E R i : K) : K :=
  D*R - R^2 - i^2

def v8 (D E R i : K) : K :=
  -D^3*R + D*R*i^2 + D*i^3 + E^2*R^2 - E^2*i^2 - E*R^2*i + E*R*i^2 + E*i^3 - R^2*i^2 +
  R*i^3

def v10 (D E R i : K) : K :=
  D^4*R + D^3*R^2 - D^3*i^2 - D^2*R*i^2 + D^2*i^3 - D*E^2*R^2 + D*E^2*i^2 - D*E*R*i^2 +
  D*E*i^3 - D*i^4 - E^3*R*i - E^2*R^2*i - E^2*R*i^2 - E^2*i^3 - E*R^3*i + E*R^2*i^2 -
  E*R*i^3 - R^3*i^2 - R*i^4

def v12 (D E R i : K) : K :=
  D*R - D*i - E*R - E*i - R^2 - R*i - i^2

def v14 (D E R i : K) : K :=
  -D^6*R - D^4*R*i^2 - D^4*i^3 - D^3*E^2*R^2 + D^3*E^2*i^2 + D^3*E*R^2*i - D^3*E*R*i^2 -
  D^3*E*i^3 - D^3*R^4 + D^3*R^2*i^2 - D^3*R*i^3 - D^2*E*R^3*i - D^2*R^3*i^2 + D^2*R^2*i^3
  + D^2*R*i^4 + D^2*i^5 - D*E^3*R^3 - D*E^3*i^3 - D*E^2*R^3*i + D*E^2*i^4 + D*E*R^4*i +
  D*E*R^3*i^2 + D*E*R^2*i^3 + D*E*R*i^4 + D*R^4*i^2 - D*R*i^5 - D*i^6 + E^4*R^3 +
  E^4*R*i^2 - E^2*R^4*i - E^2*R*i^4 - E^2*i^5 - E*R^5*i + E*R^4*i^2 - E*R^3*i^3 +
  E*R^2*i^4 + E*R*i^5 - R^5*i^2 - R^3*i^4 + R^2*i^5 - R*i^6 + i^7

variable [CharP K 3]

private theorem unit_one (D E R : K) (h4 : v4 D E R (-1) = 1)
    (h8 : v8 D E R (-1) = -1) (h10 : v10 D E R (-1) = 0)
    (h12 : v12 D E R (-1) = -1) (h14 : v14 D E R (-1) = -1) : False := by
  unfold v4 at h4
  unfold v8 at h8
  unfold v10 at h10
  unfold v12 at h12
  unfold v14 at h14
  have hR : R ≠ 0 := by
    intro h
    subst R
    apply one_ne_zero (α := K)
    linear_combination (norm := (ring_nf; reduce_mod_char!)) h4
  have hu : R = 1 ∨ E = R-D-1 := by
    rw [← sub_eq_zero, ← sub_eq_zero (a := E), ← mul_eq_zero]
    linear_combination (norm := (ring_nf; reduce_mod_char!)) -h12 - h4
  rcases hu with rfl | hu
  · have hd : D = 0 := by
      linear_combination (norm := (ring_nf; reduce_mod_char!)) h4
    subst D
    have he : E = 1 := by
      linear_combination h8
    subst E
    apply one_ne_zero (α := K)
    linear_combination (norm := (ring_nf; reduce_mod_char!)) -h14
  let X := R - D
  have hd : D = R - X := by dsimp [X]; ring
  have hx : X*R = 1 := by
    dsimp [X]
    linear_combination (norm := (ring_nf; reduce_mod_char!)) -h4
  have he : E = X - 1 := hu
  rw [hd, he] at h8 h10
  have p : -R^7 - R^4 - R^3 - R^2 = 0 := by
    linear_combination (norm := (ring_nf; reduce_mod_char!))
      R^3*h8 - (R^4*X - R^4 + R^3*X^2 + R^3 - R^2)*hx
  have q : -R^9 + R^4 - R^3 + R^2 + R = 0 := by
    linear_combination (norm := (ring_nf; reduce_mod_char!))
      R^4*h10 - (-R^7 - R^6*X - R^5*X^2 - R^5*X + R^4*X^3 + R^4*X^2 - R^4*X +
        R^3*X^2 + R^3*X - R^3 + R^2*X + R^2 + R)*hx
  have hr : R * (R+1) = 0 := by
    linear_combination (norm := (ring_nf; reduce_mod_char!))
      (R^6 - R^5 + R^4 - R^2 + R - 1)*p + (-R^4 + R^3 - R^2 - R + 1)*q
  have hr' : R = -1 := eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hr).resolve_left hR)
  rw [hr'] at hx
  have hx' : X = -1 := by linear_combination -hx
  rw [hd, he, hx', hr'] at h14
  apply one_ne_zero (α := K)
  linear_combination (norm := (ring_nf; reduce_mod_char!)) h14

private theorem unit_neg (D E R : K) (h4 : v4 D E R 1 = -1)
    (h8 : v8 D E R 1 = 1) (h10 : v10 D E R 1 = 0)
    (h12 : v12 D E R 1 = 1) (h14 : v14 D E R 1 = 1) : False := by
  unfold v4 at h4
  unfold v8 at h8
  unfold v10 at h10
  unfold v12 at h12
  unfold v14 at h14
  have h : R = 0 ∨ D = R := by
    rw [← sub_eq_zero (a := D), ← mul_eq_zero]
    linear_combination h4
  rcases h with rfl | rfl
  · have hd : D = 1-E := by
      linear_combination (norm := (ring_nf; reduce_mod_char!)) -h12
    rw [hd] at h10
    apply one_ne_zero (α := K)
    linear_combination (norm := (ring_nf; reduce_mod_char!)) -h10
  have hu : D = -1 ∨ E = 1 := by
    rw [← sub_eq_zero, ← sub_eq_zero (a := E), ← mul_eq_zero]
    linear_combination (norm := (ring_nf; reduce_mod_char!)) -h12
  rcases hu with rfl | rfl
  · have he : E = -1 := by
      linear_combination (norm := (ring_nf; reduce_mod_char!)) -h8
    rw [he] at h10
    apply one_ne_zero (α := K)
    linear_combination h10
  have hg : D^2-D-1 = 0 := by
    linear_combination (norm := (ring_nf; reduce_mod_char!)) (-D^2 + 1)*h8 + D*h10
  apply one_ne_zero (α := K)
  linear_combination (norm := (ring_nf; reduce_mod_char!)) (-D^6 - D^5 - D^3 + D^2 - 1)*hg + D*h14

/-- Normalized second-scale residue rows using the actual pressure target.
The twelfth row is represented as a cube of a quadratic polynomial. -/
structure RowMatch (D E R i y : K) : Prop where
  six : i^3 = v4 D E R i * Pressure.z 6 * y
  eight : v8 D E R i = v4 D E R i * Pressure.z 8 * y^2
  ten : v10 D E R i = v4 D E R i * Pressure.z 10 * y^3
  twelve : v12 D E R i ^ 3 = v4 D E R i * Pressure.z 12 * y^4
  fourteen : v14 D E R i = v4 D E R i * Pressure.z 14 * y^5

omit [CharP K 3] in
private theorem RowMatch.scale {D E R i y : K} (h : RowMatch D E R i y) (c : K) :
    RowMatch (c*D) (c*E) (c*R) (c*i) (c*y) := by
  obtain ⟨h6,h8,h10,h12,h14⟩ := h
  constructor
  · unfold v4 at h6 ⊢
    linear_combination c^3*h6
  · unfold v4 v8 at h8 ⊢
    linear_combination c^4*h8
  · unfold v4 v10 at h10 ⊢
    linear_combination c^5*h10
  · have he : v12 (c*D) (c*E) (c*R) (c*i) = c^2*v12 D E R i := by
      unfold v12
      ring
    rw [he, mul_pow, h12]
    unfold v4
    ring
  · unfold v4 v14 at h14 ⊢
    linear_combination c^7*h14

private theorem cube_eq {x y : K} (h : x^3 = y^3) : x = y := by
  have e : (x-y)^3 = 0 := by linear_combination (norm := (ring_nf; reduce_mod_char!)) h
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero e)

private theorem RowMatch.normalize {D E R i : K} (h : RowMatch D E R i 1)
    (hu : v4 D E R i = 1 ∨ v4 D E R i = -1) : False := by
  obtain ⟨h6,h8,h10,h12,h14⟩ := h
  have a : (Pressure.z 6 : K) = -1 := by
    rw [Pressure.z_table_le_twenty 6 (by decide)]
    norm_num [Residue.pressure]
    reduce_mod_char!
  have b : (Pressure.z 8 : K) = -1 := by
    rw [Pressure.z_table_le_twenty 8 (by decide)]
    norm_num [Residue.pressure]
    reduce_mod_char!
  have c : (Pressure.z 10 : K) = 0 := by
    rw [Pressure.z_table_le_twenty 10 (by decide)]
    norm_num [Residue.pressure]
    reduce_mod_char!
  have d : (Pressure.z 12 : K) = -1 := by
    rw [Pressure.z_table_le_twenty 12 (by decide)]
    norm_num [Residue.pressure]
    reduce_mod_char!
  have e : (Pressure.z 14 : K) = -1 := by
    rw [Pressure.z_table_le_twenty 14 (by decide)]
    norm_num [Residue.pressure]
    reduce_mod_char!
  rcases hu with hf | hf
  · rw [a, hf] at h6
    have hi : i = -1 := cube_eq (by norm_num at h6 ⊢; exact h6)
    subst i
    apply unit_one D E R hf
    · simpa [b,hf] using h8
    · simpa [c,hf] using h10
    · apply cube_eq
      norm_num [d,hf] at h12 ⊢; exact h12
    · simpa [e,hf] using h14
  · rw [a, hf] at h6
    have hi : i = 1 := cube_eq (by simpa using h6)
    subst i
    apply unit_neg D E R hf
    · simpa [b,hf] using h8
    · simpa [c,hf] using h10
    · apply cube_eq
      simpa [d,hf] using h12
    · simpa [e,hf] using h14

/-- At a unit second scale, a nonzero multiplier has residue ±1.
All remaining residues belong to the two charts in D and E. -/
theorem second_scale {D E R i y : K} (h : RowMatch D E R i y)
    (hu : y ≠ 0 → v4 D E R i ≠ 0 → v4 D E R i = y^2 ∨ v4 D E R i = -y^2)
    (hmax : D ≠ 0 ∨ E ≠ 0 ∨ R ≠ 0 ∨ i ≠ 0) :
    R = 0 ∧ i = 0 ∧ (D ≠ 0 ∨ E ≠ 0) := by
  have hzero : v4 D E R i * y = 0 := by
    by_contra hn
    have hy := right_ne_zero_of_mul hn
    have h' := h.scale y⁻¹
    rw [inv_mul_cancel₀ hy] at h'
    apply h'.normalize
    have e : v4 (y⁻¹*D) (y⁻¹*E) (y⁻¹*R) (y⁻¹*i) = (y^2)⁻¹ * v4 D E R i := by
      unfold v4
      rw [← inv_pow]
      ring
    rw [e]
    rcases hu hy (left_ne_zero_of_mul hn) with hq | hq
    · exact .inl (by rw [hq, inv_mul_cancel₀ (pow_ne_zero _ hy)])
    · exact .inr (by rw [hq, mul_neg, inv_mul_cancel₀ (pow_ne_zero _ hy)])
  obtain ⟨h6,h8,h10,h12,_⟩ := h
  have hi : i = 0 := by
    apply eq_zero_of_pow_eq_zero (n := 3)
    linear_combination h6 + (Pressure.z 6 : K)*hzero
  subst i
  have hr : R = 0 := by
    by_contra hR
    have p : E^2*R-D^3 = 0 := by
      apply (mul_eq_zero.mp (show R * (E^2*R-D^3) = 0 from ?_)).resolve_left hR
      unfold v8 at h8
      linear_combination h8 + (Pressure.z 8 : K)*y*hzero
    have q : D^4+D^3*R-D*E^2*R = 0 := by
      apply (mul_eq_zero.mp (show R * (D^4+D^3*R-D*E^2*R) = 0 from ?_)).resolve_left hR
      unfold v10 at h10
      linear_combination h10 + (Pressure.z 10 : K)*y^2*hzero
    have hd : D = 0 := by
      apply eq_zero_of_pow_eq_zero (n := 3)
      apply (mul_eq_zero.mp (show R * D^3 = 0 from ?_)).resolve_left hR
      linear_combination q + D*p
    subst D
    have he : E = 0 := by
      apply eq_zero_of_pow_eq_zero (n := 2)
      exact (mul_eq_zero.mp (by simpa using p : E^2*R = 0)).resolve_right hR
    subst E
    have hr' : v12 0 0 R 0 = 0 := by
      apply eq_zero_of_pow_eq_zero (n := 3)
      linear_combination h12 + (Pressure.z 12 : K)*y^3*hzero
    apply hR
    apply eq_zero_of_pow_eq_zero (n := 2)
    simpa [v12] using hr'
  exact ⟨hr,rfl,by simpa [hr] using hmax⟩

end Turns.Reversal.Shared
