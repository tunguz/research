import EvansEinsteinSplit
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Differentiation here is in the deformation parameter at zero, at one
fixed point of a radial slice. n = N², ell = (∂u N)/N remain fixed. -/
open Matrix Filter Topology
open scoped Matrix.Norms.Operator
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace PC3461.Evans.Einstein

theorem trace_deriv {f : ℝ → M} {h : M} (hf : HasDerivAt f h 0) :
    HasDerivAt (fun z => (f z).trace) h.trace 0 :=
  (LinearMap.toContinuousLinearMap (Matrix.traceLinearMap I ℝ ℝ)).hasFDerivAt.comp_hasDerivAt 0 hf

/-- Inverse variation follows from differentiating the inverse equation. -/
theorem inverse_deriv {g B : ℝ → M} {H b : M}
    (hg : HasDerivAt g H 0) (hb : HasDerivAt B b 0)
    (hl : ∀ᶠ z in 𝓝 (0:ℝ), B z * g z = 1) (hr : g 0 * B 0 = 1) :
    HasDerivAt B (-(B 0 * H * B 0)) 0 := by
  have hz : HasDerivAt (fun z => B z * g z) 0 0 :=
    (hasDerivAt_const 0 (1:M)).congr_of_eventuallyEq hl
  have he := (hb.fun_mul hg).unique hz
  have he' := congrArg (fun A : M => A * B 0) he
  simp only [Matrix.add_mul, Matrix.mul_assoc b, hr, Matrix.mul_one, Matrix.zero_mul] at he'
  exact hb.congr_deriv (eq_neg_of_add_eq_zero_left he')

def deltaU (B U H P : M) := B * (P - H * U)

theorem mixed_deriv {B D : ℝ → M} {H P : M}
    (hb : HasDerivAt B (-(B 0 * H * B 0)) 0) (hd : HasDerivAt D P 0) :
    HasDerivAt (fun z => B z * D z) (deltaU (B 0) (B 0 * D 0) H P) 0 := by
  refine (hb.fun_mul hd).congr_deriv ?_
  simp only [deltaU, Matrix.mul_sub, Matrix.neg_mul, Matrix.mul_assoc]
  module

/-- The constant term in the Hamiltonian constraint drops out of its variation. -/
def gauss (n : ℝ) (B R U : M) : ℝ :=
  (B * R).trace - (U.trace ^ 2 - (U * U).trace)/(4*n)

def ham (n : ℝ) (B R U H P J : M) : ℝ :=
  let V := deltaU B U H P
  (B * (J - H * B * R)).trace + ((U * V).trace - U.trace * V.trace)/(2*n)

theorem gauss_deriv {B D R : ℝ → M} {H P J : M} (n : ℝ)
    (hb : HasDerivAt B (-(B 0 * H * B 0)) 0) (hd : HasDerivAt D P 0)
    (hr : HasDerivAt R J 0) :
    HasDerivAt (fun z => gauss n (B z) (R z) (B z * D z))
      (ham n (B 0) (R 0) (B 0*D 0) H P J) 0 := by
  have hu := mixed_deriv hb hd
  refine ((trace_deriv (hb.fun_mul hr)).sub
    ((((trace_deriv hu).pow 2).sub (trace_deriv (hu.fun_mul hu))).div_const (4*n))).congr_deriv ?_
  simp only [ham, Matrix.mul_sub, Matrix.neg_mul, Matrix.mul_assoc,
    Matrix.trace_add, Matrix.trace_sub, Matrix.trace_neg]
  rw [Matrix.trace_mul_comm (deltaU _ _ _ _) _, Matrix.mul_assoc (B 0) (D 0)]
  ring

def variation (n ell : ℝ) (B D U H P Q J : M) : M :=
  J + (1/(2*n)) • (-Q + (ell-U.trace/2) • P -
    ((deltaU B U H P).trace/2) • D + P*U + Uᵀ*P - Uᵀ*H*U) + (4:ℝ) • H

theorem tangential_deriv {g B D A R : ℝ → M} {H P Q J : M} (n ell : ℝ)
    (hg : HasDerivAt g H 0)
    (hb : HasDerivAt B (-(B 0 * H * B 0)) 0) (hd : HasDerivAt D P 0)
    (ha : HasDerivAt A Q 0) (hr : HasDerivAt R J 0)
    (hb' : (B 0)ᵀ = B 0) (hd' : (D 0)ᵀ = D 0) :
    HasDerivAt (fun z => tangential n ell (R z) (D z) (A z) (B z * D z) + (4:ℝ) • g z)
      (variation n ell (B 0) (D 0) (B 0*D 0) H P Q J) 0 := by
  have hu := mixed_deriv hb hd
  have hc := (hasDerivAt_const (0:ℝ) ell).sub ((trace_deriv hu).div_const 2)
  have ht := ha.neg.add (hc.smul hd) |>.add (hd.fun_mul hu)
  refine ((hr.add (ht.const_smul (1/(2*n)))).add (hg.const_smul (4:ℝ))).congr_deriv ?_
  have he : D 0 * deltaU (B 0) (B 0*D 0) H P =
      (B 0 * D 0)ᵀ * P - (B 0 * D 0)ᵀ * H * (B 0 * D 0) := by
    simp only [deltaU, Matrix.transpose_mul, hb', hd', Matrix.mul_sub, Matrix.mul_assoc]
  simp only [variation, Pi.sub_apply, he]
  module

def evolution (n ell : ℝ) (G B D R H P J : M) : M :=
  let U := B*D
  (2*n) • (J + (4:ℝ) • H - (ham n B R U H P J / 6) • G) -
  ((deltaU B U H P).trace / 2) • D + (ell-U.trace/2) • P +
  P*U + Uᵀ*P - Uᵀ*H*U

theorem solve_tangential {n : ℝ} (hn : n ≠ 0) (ell : ℝ) (G B D R H P Q J : M) :
    variation n ell B D (B*D) H P Q J = (ham n B R (B*D) H P J / 6) • G ↔
      Q = evolution n ell G B D R H P J := by
  have h : 2*n ≠ 0 := mul_ne_zero (by norm_num) hn
  rw [← (smul_right_injective M h).eq_iff]
  simp only [variation, smul_add, smul_smul, mul_one_div_cancel h, one_smul]
  unfold evolution
  dsimp
  constructor <;> intro he
  · apply sub_eq_zero.mp
    have he' := sub_eq_zero.mpr he
    rw [show _ - _ = -((2*n) • J + (-Q + (ell-(B*D).trace/2) • P -
      ((deltaU B (B*D) H P).trace/2) • D + P*(B*D) + (B*D)ᵀ*P - (B*D)ᵀ*H*(B*D)) +
      (2*n*4) • H - (2*n*(ham n B R (B*D) H P J/6)) • G) by module, he', neg_zero]
  · rw [he]
    module

/-- Equivalence of the tangential equation Fᵢⱼ = H γᵢⱼ / 6 in radial
gauge to the solved evolution. Variations are genuine derivatives, including
the inverse metric term in the variation of the four-dimensional scalar. -/
theorem linearized_iff {g B D A R : ℝ → M} {H P Q J b : M} {n : ℝ}
    (hn : n ≠ 0) (ell : ℝ)
    (hg : HasDerivAt g H 0) (hb : HasDerivAt B b 0) (hd : HasDerivAt D P 0)
    (ha : HasDerivAt A Q 0) (hr : HasDerivAt R J 0)
    (hl : ∀ᶠ z in 𝓝 (0:ℝ), B z * g z = 1) (hi : g 0 * B 0 = 1)
    (hb' : (B 0)ᵀ = B 0) (hd' : (D 0)ᵀ = D 0) :
    deriv (fun z => tangential n ell (R z) (D z) (A z) (B z * D z) + (4:ℝ) • g z) 0 =
      (deriv (fun z => gauss n (B z) (R z) (B z * D z)) 0 / 6) • g 0 ↔
    Q = evolution n ell (g 0) (B 0) (D 0) (R 0) H P J := by
  have h := inverse_deriv hg hb hl hi
  erw [(tangential_deriv n ell hg h hd ha hr hb' hd').deriv, (gauss_deriv n h hd hr).deriv]
  exact solve_tangential hn ell _ _ _ _ _ _ _ _

#print axioms linearized_iff
#print axioms inverse_deriv
#print axioms mixed_deriv
#print axioms gauss_deriv
#print axioms tangential_deriv
#print axioms solve_tangential
end PC3461.Evans.Einstein
