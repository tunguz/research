import Turns.ReversalWalkRoot
import Turns.ReversalWalkBasis
import Turns.ReversalFirstCoordTranspose
import Turns.WalkSpecialization

/-!
# The integral rooted trace polynomial

Antisymmetry is tested in a single polynomial domain on twelve generic
entries, before any specialization. This permits cancellation of both
the integer six and the trace difference. Every commutative ring then
receives the rooted identity, with neither division nor density
hypotheses on the original matrices or their residue classes.
-/
noncomputable section
namespace Turns.Reversal
open Walk Matrix MvPolynomial

variable {R S : Type*} [CommRing R] [CommRing S]

def T (n : ℕ) := expand p n start start 0

theorem T_homogeneous (n : ℕ) : IsWeightedHomogeneous wt (T n) n := by
  simpa only [T,zero_add] using
    expand_homogeneous p 0 (by simpa only [zero_add] using p_homogeneous) n start start 0

theorem coords_transpose (A B C : Mat R) : coords Aᵀ Bᵀ Cᵀ = coords A B C := by
  have h (A B : Mat R) : (Aᵀ * Bᵀ).trace = (A * B).trace := by
    rw [← transpose_mul, trace_transpose, trace_mul_comm]
  simp only [coords, h, trace_transpose, det_transpose]

theorem coords_map (φ : R →+* S) (A B C : Mat R) :
    φ ∘ coords A B C = coords (A.map φ) (B.map φ) (C.map φ) := by
  funext i
  fin_cases i <;>
    simp [coords, Matrix.trace, Matrix.det_fin_two, Fin.sum_univ_two, Matrix.mul_apply]

theorem eval_coords_map (φ : R →+* S) (A B C : Mat R) (f : Poly) :
    φ (eval₂ (Int.castRingHom R) (coords A B C) f) =
      eval₂ (Int.castRingHom S) (coords (A.map φ) (B.map φ) (C.map φ)) f := by
  rw [eval₂_comp_left, coords_map, Subsingleton.elim (φ.comp (Int.castRingHom R))
    (Int.castRingHom S)]

abbrev Entry := Fin 3 × Fin 2 × Fin 2
abbrev Generic := MvPolynomial Entry ℤ

def gen (k : Fin 3) : Mat Generic := of fun i j => X (k,i,j)
def subst (A B C : Mat R) : Generic →+* R :=
  eval₂Hom (Int.castRingHom R) (fun t => letter A B C t.1 t.2.1 t.2.2)

theorem gen_map (A B C : Mat R) (k : Fin 3) :
    (gen k).map (subst A B C) = letter A B C k := by
  ext i j
  simp [gen, subst]

theorem trace_diff :
    (gen 0 * gen 1 * gen 2).trace ≠ ((gen 0)ᵀ * (gen 1)ᵀ * (gen 2)ᵀ).trace := by
  let A : Mat ℤ := !![0, 1; 0, 0]
  let B : Mat ℤ := !![0, 0; 1, 0]
  let C : Mat ℤ := !![1, 0; 0, 0]
  intro h
  have e := congrArg (subst A B C) h
  norm_num [Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply, gen, subst, letter,
    A, B, C] at e

private theorem moment_pair (A B C : Mat R) (n : ℕ) :
    moment (rule A C (fun _ _ => B)) n =
      6 * (eval₂ (Int.castRingHom R) (coords A B C) (T n) +
      eval₂ (Int.castRingHom R) (coords A B C) (expand q n start start 0) *
        (A * B * C).trace) := by
  rw [expand_trace]
  simp_rw [trace_word]
  exact congrArg (fun z => 6 * z)
    (expand_pq p q (eval₂Hom (Int.castRingHom R) (coords A B C))
      (A * B * C).trace n start start 0)

private theorem rooted_generic (n : ℕ) :
    (walkBlock (rule (gen 0) (gen 2) (fun _ _ => gen 1)) n start start 0).trace =
      eval₂ (Int.castRingHom Generic) (coords (gen 0) (gen 1) (gen 2)) (T n) := by
  have h₆ : (6 : Generic) ≠ 0 := by norm_num
  have ht := moment_transpose (gen 0) (gen 1) (gen 2) n
  rw [moment_pair, moment_pair, coords_transpose] at ht
  have he := add_left_cancel (mul_left_cancel₀ h₆ ht)
  have hq := (mul_eq_mul_left_iff.mp he).resolve_left (Ne.symm trace_diff)
  apply mul_left_cancel₀ h₆
  rw [← rooted, moment_pair, hq, zero_mul, add_zero]

private theorem map_root (φ : R →+* S) (A B C : Mat R) (n : ℕ) :
    φ (walkBlock (rule A C (fun _ _ => B)) n start start 0).trace =
      (walkBlock (rule (A.map φ) (C.map φ) (fun _ _ => B.map φ)) n start start 0).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, walkBlock, Matrix.of_apply, map_sum, map_walks,
    map_rule]
  rfl

theorem rooted_eq (A B C : Mat R) (n : ℕ) :
    (walkBlock (rule A C (fun _ _ => B)) n start start 0).trace =
      eval₂ (Int.castRingHom R) (coords A B C) (T n) := by
  have h := congrArg (subst A B C) (rooted_generic n)
  rw [map_root, eval_coords_map, gen_map, gen_map, gen_map] at h
  exact h

theorem moment_eq (A B C : Mat R) (n : ℕ) :
    moment (rule A C (fun _ _ => B)) n =
      6 * eval₂ (Int.castRingHom R) (coords A B C) (T n) := by
  rw [rooted, rooted_eq]

end Turns.Reversal
