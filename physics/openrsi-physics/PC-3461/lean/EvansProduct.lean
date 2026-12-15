import EvansData
import Mathlib.Algebra.BigOperators.Fin

/- Kernel computation on integers only. The unrolled product is proved
equal to the ordinary matrix product before it is used for real bounds. -/
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
namespace PC3461.Evans

def times (a b : MatZ) : MatZ := Matrix.of fun i j =>
    a i 0 * b 0 j +
    a i 1 * b 1 j +
    a i 2 * b 2 j +
    a i 3 * b 3 j +
    a i 4 * b 4 j +
    a i 5 * b 5 j +
    a i 6 * b 6 j +
    a i 7 * b 7 j +
    a i 8 * b 8 j +
    a i 9 * b 9 j +
    a i 10 * b 10 j +
    a i 11 * b 11 j +
    a i 12 * b 12 j +
    a i 13 * b 13 j +
    a i 14 * b 14 j

def flip (i : Ix) : ℤ := if i = 11 then -1 else 1
theorem pre_bound : ∀ i j, |pre i j| ≤ 10^43 := by decide +kernel
theorem post_bound : ∀ i j, |post i j| ≤ 10^28 := by decide +kernel
theorem lo_times : ∀ i j, times pre boxLo i j - leftLo i j = 0 := by decide +kernel
theorem hi_times : ∀ i j, times pre boxHi i j - leftHi i j = 0 := by decide +kernel
theorem lo_diag : ∀ i, 5*10^87 < times leftLo post i i := by decide +kernel
theorem hi_diag : ∀ i, 5*10^87 < flip i * times leftHi post i i := by decide +kernel
theorem lo_off : ∀ i j, i ≠ j → |times leftLo post i j| ≤ 10^85 := by decide +kernel
theorem hi_off : ∀ i j, i ≠ j → |times leftHi post i j| ≤ 10^85 := by decide +kernel

theorem times_eq (a b : MatZ) : times a b = a * b := by
  ext i j
  simp only [Ix, times, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_succ,
    Finset.univ_eq_empty, Finset.sum_empty, add_zero, add_assoc]
  rfl

#print axioms times_eq
#print axioms pre_bound
#print axioms post_bound
#print axioms lo_times
#print axioms hi_times
#print axioms lo_diag
#print axioms hi_diag
#print axioms lo_off
#print axioms hi_off
end PC3461.Evans
