import EvansIngoingChart
import EvansFutureOrder

/-! Rescale the stationary time one-form by y. Its pole disappears
while the derivative of the Hopf angle cancels the whole radial part
of the fibre one-form. The corresponding diagonal factors are exactly
the powers in the vanishing orders of the ten amplitudes. -/
open Set Matrix Finset
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace PC3461.Evans.Future
open Symbol

abbrev Frame := Matrix (Fin 4) Idx ℝ
abbrev Block := Matrix (Fin 4) (Fin 4) ℝ

def proj : Frame := !![1,0,0,0,0; 0,1,0,0,0; 0,0,1,0,0; 0,0,0,1,0]

theorem proj_block (H : Block) (i j : Fin 4) :
    (projᵀ * H * proj) i.castSucc j.castSucc = H i j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [proj,Matrix.mul_apply,Fin.sum_univ_succ]

theorem proj_last (H : Block) (i : Idx) :
    (projᵀ * H * proj) i 4 = 0 := by
  rw [Matrix.mul_apply]
  apply sum_eq_zero
  intro j _
  fin_cases j <;> simp [proj]

theorem proj_first (H : Block) (i : Idx) :
    (projᵀ * H * proj) 4 i = 0 := by
  rw [Matrix.mul_assoc,Matrix.mul_apply]
  apply sum_eq_zero
  intro j _
  fin_cases j <;> simp [proj]

def scale (y : ℝ) : Block := diagonal ![y,1,1,1]
def basis (y m : ℝ) : Frame := Geometry.coframe (y/X y) m * proj

def frame (y m : ℝ) : Frame :=
  !![y^2/X y,0,0,0,-speed y/X y;
     twist y,1,0,m/2,0;
     0,0,1,0,0;
     0,0,0,1,0]

theorem frame_eq {y : ℝ} (hy : 0 < y) (m : ℝ) :
    frame y m = scale y * basis y m * jac y := by
  have h : Geometry.cross (y / X y) / fibre (y / X y) = twist y :=
    (Geometry.kerr_chart hy).2.2.2.2.1
  ext i j
  rw [Matrix.mul_assoc,scale,diagonal_mul]
  fin_cases i <;> fin_cases j <;> norm_num [frame,basis,proj,jac,
    Geometry.coframe,Matrix.mul_apply,Fin.sum_univ_succ,h,Idx,pole] <;>
    field_simp

theorem amplitudes_scale (m y p : ℝ) (q Q : Fin 10 → ℝ)
    (hq : ∀ l, Q l = p * y ^ order l * q l) :
    Geometry.amplitudes m Q =
      p • ((scale y)ᵀ * Geometry.amplitudes m q * scale y) := by
  ext i j
  rw [Matrix.smul_apply,scale,diagonal_transpose,mul_diagonal,diagonal_mul]
  fin_cases i <;> fin_cases j <;>
    norm_num [Geometry.amplitudes,hq,order] <;> ring

theorem project_basis (y m : ℝ) (H : Block) :
    (basis y m)ᵀ * H * basis y m =
      projᵀ * ((Geometry.coframe (y / X y) m)ᵀ * H * Geometry.coframe (y / X y) m) * proj := by
  simp only [basis,transpose_mul,Matrix.mul_assoc]

theorem inner_field (s : Rate) (a : Amplitude) (τ : ℝ) (p : Domain) :
    (response .inner s a τ p).field = (Real.exp (w s * τ) * X p.r) •
      ((basis p.r p.m)ᵀ * Geometry.amplitudes p.m (Q .inner s a p) * basis p.r p.m) := by
  have hr (i : Idx) : (response .inner s a τ p).field 4 i = 0 := by
    change W .inner s a τ p (fun t => (top 4 i t).v) = 0
    have he : orient 4 i = orient i 4 := funext (orient_symm 4 i)
    simp only [top,he]
    exact W_radial .inner s a τ p i
  rw [project_basis]
  ext i j
  rw [Matrix.smul_apply,smul_eq_mul]
  induction i using Fin.lastCases with
  | last => rw [show Fin.last 4 = (4:Idx) from rfl,proj_first,hr,mul_zero]
  | cast i =>
    induction j using Fin.lastCases with
    | last =>
      rw [show Fin.last 4 = (4:Idx) from rfl,proj_last,mul_zero]
      exact W_radial .inner s a τ p i.castSucc
    | cast j =>
      rw [proj_block,mul_assoc]
      exact W_tangent .inner s a τ p i j

#print axioms frame_eq
#print axioms amplitudes_scale
#print axioms inner_field
end PC3461.Evans.Future
