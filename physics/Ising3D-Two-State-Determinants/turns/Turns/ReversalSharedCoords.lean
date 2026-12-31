import Turns.ReversalWalkInvariant
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! # Five-parameter normal form at a shared eigenvalue

The relation on the left row is sufficient, even for singular triples.
The entries of `stdA`, `stdB` and `stdC` are integral polynomials. -/
noncomputable section
namespace Turns.Reversal.Shared
open Matrix Walk

variable {K : Type*} [CommRing K]

def stdA (u x r : K) : Mat K := !![u,1;2*r^2,x]
def stdB (r b i : K) : Mat K := !![0,0;2*r*b-i,b]
def stdC (r : K) : Mat K := !![0,-1;2*r^2,2*r]

def point (u x r b i : K) : Fin 9 → K :=
  ![u+x,b,2*r,u*x-2*r^2,0,2*r^2,(x+2*r)*b-i,2*x*r,i]

def val (u x r b i : K) (n : ℕ) :=
  MvPolynomial.eval₂ (Int.castRingHom K) (point u x r b i) (T n)

theorem std_coords (u x r b i : K) :
    coords (stdA u x r) (stdB r b i) (stdC r) = point u x r b i := by
  funext k
  fin_cases k <;>
    simp [coords, point, stdA, stdB, stdC, Matrix.trace, Matrix.det_fin_two,
      Fin.sum_univ_two] <;> ring

theorem point_smul (u x r b i t : K) (k : Fin 9) :
    point (t*u) (t*x) (t*r) (t*b) (t^2*i) k = t^(wt k)*point u x r b i k := by
  fin_cases k <;> simp [point, wt] <;> ring

/-- Scaling even if the factor vanishes, by weighted homogeneity. -/
theorem val_smul (u x r b i t : K) (n : ℕ) :
    val (t*u) (t*x) (t*r) (t*b) (t^2*i) n = t^n * val u x r b i n := by
  unfold val
  rw [MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro d hd
  have hw := T_homogeneous n (MvPolynomial.mem_support_iff.mp hd)
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Nat.mul_comm (d _) ] at hw
  simp only [point_smul, mul_pow, ← pow_mul, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [hw]
  ring

section Field
variable {F : Type*} [Field F] [CharZero F]

theorem shared_coords (A B C : Mat F) (u δ l : F)
    (hK : A - C = !![u,0;0,δ])
    (hA : ![1,l] ᵥ* (A+C) = u • ![1,l])
    (hB : ![1,l] ᵥ* B = 0) (ht : (C^2).trace = 0) :
    coords A B C = point u (δ+C.trace) (C.trace/2) B.trace (B*C).trace := by
  have hA' : A = !![u,0;0,δ] + C := sub_eq_iff_eq_add.mp hK
  subst A
  have hc := congrFun hA 0
  have hd := congrFun hA 1
  have hb := congrFun hB 0
  have he := congrFun hB 1
  simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two] at hc hd hb he
  have c0 : C 0 0 = -l*C 1 0 := by linear_combination hc/2
  have c1 : C 0 1 = l*(u-δ)/2-l*C 1 1 := by linear_combination hd/2
  have b0 : B 0 0 = -l*B 1 0 := by linear_combination hb
  have b1 : B 0 1 = -l*B 1 1 := by linear_combination he
  simp [Matrix.trace, pow_two, Matrix.mul_apply, Fin.sum_univ_two, c0,c1] at ht
  funext k
  fin_cases k <;>
    simp [coords,point,Matrix.trace, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
      c0,c1,b0,b1] <;> first | ring1 | linear_combination ht/2 | linear_combination -ht/2

/-- The resulting five parameters give exactly the same Laurent moments
in every degree. Both orientations of the common eigenvector are allowed. -/
theorem shared_moments (A B C : Mat F) (δ l : F)
    (hK : A - C = !![1,0;0,δ])
    (h : (![1,l] ᵥ* (A+C) = ![1,l] ∧ ![1,l] ᵥ* B = 0) ∨
         (![1,l] ᵥ* (Aᵀ+Cᵀ) = ![1,l] ∧ ![1,l] ᵥ* Bᵀ = 0))
    (ht : (C^2).trace = 0) (n : ℕ) :
    moment (rule A C (fun _ _ => B)) n =
      6 * val 1 (δ+C.trace) (C.trace/2) B.trace (B*C).trace n := by
  rw [moment_eq, val]
  suffices h : coords A B C = point 1 (δ+C.trace) (C.trace/2) B.trace (B*C).trace by rw [h]
  rcases h with h | h
  · exact shared_coords A B C 1 δ l hK (by simpa using h.1) h.2 ht
  · have hKt : Aᵀ - Cᵀ = !![1,0;0,δ] := by
      rw [← Matrix.transpose_sub, hK]
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    have htt : (Cᵀ^2).trace = 0 := by rwa [← Matrix.transpose_pow, Matrix.trace_transpose]
    have he := shared_coords Aᵀ Bᵀ Cᵀ 1 δ l hKt (by simpa using h.1) h.2 htt
    rw [coords_transpose, Matrix.trace_transpose, Matrix.trace_transpose,
      ← Matrix.transpose_mul, Matrix.trace_transpose, Matrix.trace_mul_comm C B] at he
    exact he

end Field
end Turns.Reversal.Shared
