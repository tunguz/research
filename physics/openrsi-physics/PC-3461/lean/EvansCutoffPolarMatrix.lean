import EvansCutoffDisk

/-! Polarization gives an actual smooth symmetric matrix on each disk.
Away from its center it equals the pullback by the polar differential,
including the radial row and column. -/
open Set Matrix Finset
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
noncomputable section
namespace PC3461.Evans.Symbol.Polar

def diskTensor (s : Rate) (a b g : Amplitude) (σ : ℝ) (x : Coord) : Square :=
  let q := cutoffDisk s a b g σ x
  Matrix.of fun i j => (q (axis i + axis j) - q (axis i) - q (axis j)) / 2

def diskJac (σ : ℝ) (x : Coord) : Square :=
  Matrix.of fun i j => pushed σ x (axis j) i

theorem pushed_eq (σ : ℝ) (x v : Coord) :
    pushed σ x v = ![v 0,v 1-σ/2*(az x v/radius x),north σ x v,az x v/radius x,v 4] := by
  funext i
  fin_cases i <;> rfl

theorem diskJac_velocity (σ : ℝ) (x v : Coord) :
    diskJac σ x *ᵥ v = pushed σ x v := by
  funext i
  fin_cases i <;>
    norm_num [diskJac,mulVec,dotProduct,Idx,Fin.sum_univ_succ,pushed_eq,north,az,
      axis,div_eq_mul_inv] <;> ring

theorem harmonic_symm (u : ℝ) (Q : ℝ → Fin 10 → ℝ) (τ : ℝ) (p : Domain)
    (i j : Idx) : harmonicField u Q τ p i j = harmonicField u Q τ p j i := by
  simp only [harmonicField,of_apply,driver_symm p _ i j]

theorem cutoff_symm (s : Rate) (a b g : Amplitude) (τ : ℝ) (p : Domain)
    (hw : p.w = w s) : (cutoffField s a b g τ p)ᵀ = cutoffField s a b g τ p := by
  ext i j
  rw [cutoff_parts _ _ _ _ _ _ hw]
  simp only [transpose_apply,Matrix.add_apply,Matrix.smul_apply,harmonic_symm _ _ _ _ j i,
    radialPair,Matrix.of_apply]
  rw [add_comm (axis 4 j * _)]

private theorem polarize (U : Square) (hs : Uᵀ = U) (v w : Coord) :
    ((v+w) ⬝ᵥ (U *ᵥ (v+w)) - v ⬝ᵥ (U *ᵥ v) - w ⬝ᵥ (U *ᵥ w)) / 2 =
      v ⬝ᵥ (U *ᵥ w) := by
  have he : w ⬝ᵥ (U *ᵥ v) = v ⬝ᵥ (U *ᵥ w) := by
    rw [dotProduct_mulVec,← mulVec_transpose,hs,dotProduct_comm]
  rw [mulVec_add,add_dotProduct,dotProduct_add,dotProduct_add,he]
  ring

variable {s : Rate} {a b g : Amplitude} {σ : ℝ}

theorem diskTensor_symm (s : Rate) (a b g : Amplitude) (σ : ℝ) (x : Coord) :
    (diskTensor s a b g σ x)ᵀ = diskTensor s a b g σ x := by
  ext i j
  simp only [diskTensor,transpose_apply,of_apply]
  rw [add_comm (axis j)]; ring

theorem diskTensor_smooth (h : GrowingField s a b g) (hσ : σ^2 = 1) (i j : Idx) :
    ContDiffOn ℝ ∞ (fun x => diskTensor s a b g σ x i j) disk :=
  (((cutoffDisk_smooth h hσ (axis i + axis j)).sub
    (cutoffDisk_smooth h hσ (axis i))).sub (cutoffDisk_smooth h hσ (axis j))).div
    contDiffOn_const (fun _ _ => two_ne_zero)

theorem diskTensor_agrees (s : Rate) (a b g : Amplitude) (hσ : σ^2 = 1)
    {x : Coord} (hx : x ∈ disk) (hr : 0 < radius x) :
    let p := point hσ hx hr (w s) (by linarith [(Arb.w_bounds s).1])
    diskTensor s a b g σ x =
      (diskJac σ x)ᵀ * cutoffField s a b g (x 0) p * diskJac σ x := by
  intro p
  have hs := cutoff_symm s a b g (x 0) p rfl
  ext i j
  have he : pushed σ x (axis i + axis j) =
      pushed σ x (axis i) + pushed σ x (axis j) := by
    rw [← diskJac_velocity,← diskJac_velocity,← diskJac_velocity,mulVec_add]
  simp only [diskTensor,of_apply,cutoffDisk_agrees s a b g hσ hx hr,he]
  rw [polarize _ hs,mul_assoc]
  simp only [Matrix.mul_apply,transpose_apply,diskJac,of_apply,dotProduct,mulVec]

#print axioms diskJac_velocity
#print axioms cutoff_symm
#print axioms diskTensor_symm
#print axioms diskTensor_smooth
#print axioms diskTensor_agrees
end PC3461.Evans.Symbol.Polar
