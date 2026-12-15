import EvansReflectPolarFrame

/-! Identify the smooth disk formula with the rescaled metric on every
overlap, including the punctured polar disk at ρ = 0. Independence of
the source from ε holds at the centers of the disks as well. -/
open Set Matrix
set_option autoImplicit false
set_option maxHeartbeats 4400000
noncomputable section
namespace PC3461.Evans.Reflect
open Symbol.Polar

def diskPoint (σ : ℝ) (x : Coord) : Coord := Function.update x 2 (lat σ x)

def spatialBlock (s : Rate) (a : Amplitude) (ε : ℝ) (x : Coord) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => extension s a ε x i.castSucc j.castSucc

theorem spatialBlock_eq (s : Rate) (a : Amplitude) (ε : ℝ) (x : Coord) :
    spatialBlock s a ε x =
    Geometry.metric (t (x 4)) (x 2) + (ε*(x 4)^4 * -Real.exp (w s*x 0)) •
      ((frame x)ᵀ * Geometry.amplitudes (x 2) (modes s a (x 4)) * frame x) := by
  ext i j
  simp only [spatialBlock,of_apply,extension,base,coefficient,block,
    Fin.lastCases_castSucc,tangential,stress,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  ring

theorem base_quad (t μ : ℝ) (v : Fin 4 → ℝ) :
    v ⬝ᵥ (Geometry.metric t μ *ᵥ v) =
    -timeCoeff t * (t*v 0)^2 +
      fibre t * (Geometry.cross t / fibre t * v 0 + v 1 + μ/2*v 3)^2 +
      (v 2^2/(1-μ^2)+(1-μ^2)*v 3^2)/4 := by
  rw [← Geometry.metric_from_coframe,← mulVec_mulVec,← mulVec_mulVec,
    dotProduct_mulVec,vecMul_transpose]
  norm_num [Geometry.coframe,Geometry.diagonalMetric,Matrix.diagonal_apply,mulVec,
    dotProduct,Fin.sum_univ_succ,div_eq_mul_inv]
  ring

theorem coeff_quad (s : Rate) (a : Amplitude) (x : Coord) (v : Fin 4 → ℝ) :
    v ⬝ᵥ (((frame x)ᵀ * Geometry.amplitudes (x 2) (modes s a (x 4)) * frame x) *ᵥ v) =
      shape (modes s a (x 4)) (x 2) (t (x 4)*v 0)
        (Geometry.cross (t (x 4)) / fibre (t (x 4)) * v 0 + v 1 + x 2/2*v 3)
        (v 2) ((1-(x 2)^2)*v 3) ((v 2)^2/(1-(x 2)^2)+(1-(x 2)^2)*(v 3)^2) := by
  rw [← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,vecMul_transpose,ampl]
  norm_num [frame,Geometry.coframe,mulVec,dotProduct,Fin.sum_univ_succ,add_assoc]

theorem polar_source (s : Rate) (a : Amplitude) (ε σ : ℝ) (x v : Coord)
    (hr : x 4 = 0) : polarExtension s a ε σ x v = polarBase σ x v := by
  simp [polarExtension,hr]

variable {σ : ℝ} (hσ : σ^2 = 1) {x : Coord} (hx : x ∈ patch)
  (hr : 0 < Symbol.Polar.radius x)
include hσ hx hr

theorem diskPoint_mem : diskPoint σ x ∈ strip := by
  have hh := lat_sq_patch hσ hx
  simp only [strip,mem_ofPred_eq,diskPoint,Function.update_self,
    Function.update_of_ne (show (4:Symbol.Idx) ≠ 2 by decide)]
  exact ⟨hx.1,by constructor <;> nlinarith⟩

private theorem round_patch (v : Coord) :
    north σ x v ^ 2 / Symbol.Polar.radius x +
      Symbol.Polar.radius x * (az x v / Symbol.Polar.radius x)^2 = roundBase σ x v := by
  let u : Coord := Function.update x 4 1
  have hu : u ∈ disk := by simpa [u,disk,Symbol.Polar.radius] using hx.2
  have hv : 0 < Symbol.Polar.radius u := by simpa [u,Symbol.Polar.radius] using hr
  simpa [roundBase,u,lat,az,north,Symbol.Polar.radius] using base_round hσ hu hv v

private theorem bundle_patch (v : Coord) (a : ℝ) :
    a + (v 1-σ/2*(az x v/Symbol.Polar.radius x)) +
      lat σ x/2*(az x v/Symbol.Polar.radius x) = a + v 1 - az x v/(2*(σ+lat σ x)) := by
  let u : Coord := Function.update x 4 1
  have hu : u ∈ disk := by simpa [u,disk,Symbol.Polar.radius] using hx.2
  have hv : 0 < Symbol.Polar.radius u := by simpa [u,Symbol.Polar.radius] using hr
  simpa [u,lat,az,Symbol.Polar.radius] using bundle hσ hu hv v a

theorem polar_agrees (s : Rate) (a : Amplitude) (ε : ℝ) (v : Coord) :
    polarExtension s a ε σ x v =
      angular σ x v ⬝ᵥ (spatialBlock s a ε (diskPoint σ x) *ᵥ angular σ x v) +
        normal (x 4) * v 4 ^ 2 := by
  have h : 1 - lat σ x^2 = Symbol.Polar.radius x := by rw [lat_sq_patch hσ hx]; ring
  rw [spatialBlock_eq,add_mulVec,dotProduct_add,smul_mulVec,dotProduct_smul,
    smul_eq_mul,base_quad,coeff_quad]
  simp only [diskPoint,Function.update_self,
    Function.update_of_ne (show (4:Symbol.Idx) ≠ 2 by decide),
    Function.update_of_ne (show (0:Symbol.Idx) ≠ 2 by decide),
    angular,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,h]
  rw [round_patch hσ hx hr,bundle_patch hσ hx hr,mul_div_cancel₀ _ hr.ne']
  unfold polarExtension polarBase polarCoeff vertical
  ring

#print axioms polar_source
#print axioms polar_agrees
end PC3461.Evans.Reflect
