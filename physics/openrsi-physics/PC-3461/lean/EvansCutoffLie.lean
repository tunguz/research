import EvansCutoffData

/-! Product rule in the five-coordinate Lie derivative. The transition
term lowers the index of the generator with the background metric, then
symmetrizes with dy. The yy entry therefore occurs with multiplicity two. -/
open Matrix Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace PC3461.Evans.Symbol

theorem extraCoef_val (p : Domain) (i j l : Idx) :
    (extraCoef i j l).v.val p = ∑ k,
      ((met k j).v.val p * (axis 4 i * (xiBasis k l).v.val p) +
       (met i k).v.val p * (axis 4 j * (xiBasis k l).v.val p)) := by
  rw [← add5_real]
  by_cases hi : i = 4 <;> by_cases hj : j = 4 <;>
    simp [extraCoef,axis,hi,hj,add5]
  ring

theorem extraCoef_apply (V : ℝ → Amplitude) (τ : ℝ) (p : Domain) (i j : Idx) :
    Real.exp (p.w*τ) * ∑ l, (extraCoef i j l).v.val p * V p.r l =
      ∑ k, ((met k j).v.val p * (axis 4 i * xi V τ p k) +
       (met i k).v.val p * (axis 4 j * xi V τ p k)) := by
  simp only [extraCoef_val,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  simp only [xi,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem cut_xi (V : ℝ → Amplitude) (τ : ℝ) (p : Domain) (i : Idx) :
    xi (cutDisplacement V) τ p i = cutoff p.r * xi V τ p i := by
  simp only [xi,cutDisplacement,Pi.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

variable (V : ℝ → Amplitude) (τ : ℝ) (p : Domain)
  (hv : ∀ i, HasDerivAt (fun y => V y i) ((L p.r p.w *ᵥ V p.r) i / p.r) p.r)
include hv

theorem cut_xi_deriv (k i : Idx) :
    deriv (xiLine (cutDisplacement V) τ p k i) 0 =
      cutoff p.r * deriv (xiLine V τ p k i) 0 +
      deriv cutoff p.r * axis 4 k * xi V τ p i := by
  have hh := (cutoff_hasDeriv (slide p k 0).r).comp 0 (slide_r p k)
  have hd := hh.mul ((xi_residual V τ p hv k i).differentiableAt.hasDerivAt)
  have he : xiLine (cutDisplacement V) τ p k i =
      (cutoff ∘ fun z => (slide p k z).r) * xiLine V τ p k i :=
    funext (fun _ => cut_xi _ _ _ _)
  rw [he,hd.deriv,Function.comp_apply,slide_zero]
  have hz : xiLine V τ p k i 0 = xi V τ p i := by rw [xiLine,advance_zero,slide_zero]
  rw [hz,add_comm]

theorem cutoff_lie_of_deriv (i j : Idx) :
    lie (cutDisplacement V) τ p i j =
      cutoff p.r * lie V τ p i j +
      deriv cutoff p.r * (Real.exp (p.w*τ) *
        ∑ l, (extraCoef i j l).v.val p * V p.r l) := by
  rw [extraCoef_apply]
  simp only [lie,cut_xi,cut_xi_deriv V τ p hv,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

omit hv in
theorem cutoff_lie (s : Rate) (g : Amplitude) (τ : ℝ) (p : Domain)
    (hw : p.w = w s) (i j : Idx) :
    lie (cutDisplacement (displacement (w s) g)) τ p i j =
      cutoff p.r * lie (displacement (w s) g) τ p i j +
      deriv cutoff p.r * (Real.exp (p.w*τ) *
        ∑ l, (extraCoef i j l).v.val p * displacement (w s) g p.r l) := by
  apply cutoff_lie_of_deriv
  rw [hw]
  exact displacement_deriv (w s) g p.hr

#print axioms extraCoef_val
#print axioms cut_xi_deriv
#print axioms cutoff_lie
end PC3461.Evans.Symbol
