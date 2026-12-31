import Turns.ReversalProjectionMomentsEta
import Turns.ReversalProjectionMomentsEuler

/-! # Signed decomposition of every graded coefficient of the tensor logarithm

Apply cyclic invariance after the parameter grading. Extracting the three
remaining degrees and shifting by explicit and implicit powers of a₀ are
linear operations. The decomposition is therefore valid before and after
clearing negative Laurent powers, without a change of the denominators.
-/
noncomputable section
namespace Turns.Reversal.ProjectionMoments.Pole
open PowerSeries Input.Formula RepeatDegree Finset

variable {R : Type*} [CommRing R]

theorem perm_phi :
    (perm R).comp (φ R) = (φ R).comp (rot R⟦X⟧) := by
  apply RingHom.ext
  intro P
  simp only [perm, RingHom.comp_apply, φ, map_C]
  congr 1
  ext1 n
  ext e
  rw [coeff_map, rot_coeff, coeff_lift, coeff_lift, rot_coeff]

variable (A : Input R⟦X⟧)

theorem perm_graded : perm R (graded A) = graded A := by
  have ht : perm R (C X) = C X := by rw [perm, map_C, map_X]
  rw [graded, value_map, perm_phi, ht, Input.permX]
  simp only [value, delta, pairTerm, H, F, L, RingHom.comp_apply, map_add, map_sub,
    map_mul, rot_const, A.rot_w, A.rot_S, A.rot_pair,
    show (0:Fin 3) + 1 = 1 from rfl, show (1:Fin 3) + 1 = 2 from rfl,
    show (2:Fin 3) + 1 = 0 from rfl]
  ring

variable [Algebra ℚ R]

theorem symmetry (n y : ℕ) : Symm (coeff n (coeff y (logOf (graded A)))) := by
  have he : perm R (logOf (graded A)) = logOf (graded A) := by
    rw [perm, ← log_map _ _ (graded_constant A)]
    exact congrArg logOf (perm_graded A)
  intro e
  have h := congrArg (fun f => coeff n (coeff y f)) he
  simp only [perm, coeff_map] at h
  rw [← rot_coeff, h]

namespace Explicit
variable (M B ρ ℓ p E q : R)

def signed (R : Type*) [CommRing R] (v : ℤ) : Explicit.A R :=
  omegaSeries R⟦X⟧ v + 2 * xi R⟦X⟧ v

def fullPiece (r n j : ℕ) : R⟦X⟧ :=
  mk fun y => coeff j (coeff r (project
    (coeff n (coeff y (logOf (graded (family M B ρ ℓ p E q)))))
    (signed R) (signed R) (signed R)))

theorem piece_formula (r n j : ℕ) :
    let f := fun m => piece M B ρ ℓ p E q m r n j
    fullPiece M B ρ ℓ p E q r n j = Projection.total (f 0) (f 1) (f 2) (f 3) := by
  intro f
  ext1 y
  simp only [fullPiece, coeff_mk, Projection.total, map_add, coeff_ofNat_mul, f, piece,
    coeff_transpose, projected, output]
  have h := tensor (symmetry (family M B ρ ℓ p E q) n y) (omegaSeries R⟦X⟧) (xi R⟦X⟧)
  have hh := congrArg (fun G => coeff j (coeff r G)) h
  simp only [map_add, coeff_ofNat_mul] at hh
  exact hh

def fullCleared (N : ℕ) : R⟦X⟧ :=
  ∑ i ∈ window N, X^(N-move i) * C (ρ^move i) * fullPiece M B ρ ℓ p E q i.1.2 i.1.1 i.2

def full (N : ℕ) : R⟦X⟧ := Decay.PoleGroup.tail N (fullCleared M B ρ ℓ p E q N)

theorem full_cleared (N : ℕ) :
    let f := cleared M B ρ ℓ p E q N
    fullCleared M B ρ ℓ p E q N = Projection.total (f 0) (f 1) (f 2) (f 3) := by
  intro f
  simp only [fullCleared, piece_formula, Projection.total, f, cleared, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  ring

theorem full_formula (N : ℕ) :
    let f := nonnegative M B ρ ℓ p E q N
    full M B ρ ℓ p E q N = Projection.total (f 0) (f 1) (f 2) (f 3) := by
  intro f
  ext1 y
  simp only [full, full_cleared, Projection.total, f, nonnegative, Decay.PoleGroup.coeff_tail,
    map_add, coeff_ofNat_mul]

theorem signed_zero (r n j : ℕ) (hj : n < j) :
    fullPiece M B ρ ℓ p E q r n j = 0 := by
  simp [piece_formula, Projection.total, piece_zero _ _ _ _ _ _ _ _ _ n j hj]

end Explicit
end Turns.Reversal.ProjectionMoments.Pole
