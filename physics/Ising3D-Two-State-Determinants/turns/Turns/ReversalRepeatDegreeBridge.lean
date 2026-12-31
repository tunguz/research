import Turns.ReversalRepeatDegreeRaw

/-!
# Repeated-root degree bounds in the ordinary bond expansion

The raw tensor is transposed *before* computing its logarithm in t.
Removing the three Y factors commutes with projection of the logarithm.
The resulting logarithm vanishes both at t = 0 and at ρ = 0, so its
exponential may be taken in either order.
-/

noncomputable section
namespace Turns.RepeatDegree
open PowerSeries Axis

variable {K : Type*} [Field K] [CharZero K]

private theorem log_local (a b : (Three K)⟦X⟧)
    (ha : constantCoeff a = 1) (hb : constantCoeff b = 1) :
    logOf (a*b) = logOf a + logOf b := by
  exact Axis.logOf_mul (S:=Three K) a b ha hb

private theorem log_product_sum
    (y : Fin 3 → (Three K)⟦X⟧)
    (yc : ∀ i, constantCoeff (transpose _ (y i)) = 1)
    (a : (Three K)⟦X⟧) (ac : constantCoeff a = 1)
    (atc : constantCoeff (transpose _ a) = 1) :
    logOf (transpose _ (y 0*y 1*y 2*a)) =
      logOf (transpose _ (y 0)) + logOf (transpose _ (y 1)) +
      logOf (transpose _ (y 2)) + transpose _ (logOf a) := by
  have h := transpose_log (R:=AxisRing K) a
  specialize h (by exact ac) (by exact atc)
  rw [map_mul, map_mul, map_mul]
  erw [h]
  rw [log_local _ _ (by simp only [map_mul, yc, one_mul]) atc,
    log_local _ _ (by simp only [map_mul, yc, one_mul]) (yc 2),
    log_local _ _ (yc 0) (yc 1)]

theorem project_normalized_log
    (a : (Three K)⟦X⟧) (ac : constantCoeff a = 1)
    (atc : constantCoeff (transpose _ a) = 1) :
    projectSeries (logOf (transpose _
      ((1+px-pz 0)*(1+px-pz 1)*(1+px-pz 2)*a))) =
      transpose K (projectSeries (logOf a)) := by
  have he := log_product_sum (K:=K) (fun j => (1 + px - pz j : (Three K)⟦X⟧))
    (fun j => transposed_Y_constant (K:=K) j) a ac atc
  rw [he, projectSeries_add, projectSeries_add, projectSeries_add, transposed_Y, transposed_Y,
    transposed_Y, zero_add, zero_add, zero_add, transpose_project]

/-- The outer variable of this series counts individual bonds, and its
coefficients are themselves power series in the grading variable. -/
def bondTensor (u b d e g i h : K) := transpose (AxisRing K) (rawTensor u b d e g i h)

theorem bond_bridge (u b d e g i h : K) (hh : 2*h = 1) :
    projectSeries (logOf (bondTensor u b d e g i h)) =
      transpose K (projectSeries (logOf (tensor u b d e g i))) ∧
    normSeries (bondTensor u b d e g i h) = transpose K (normSeries (tensor u b d e g i)) := by
  have ht : projectSeries (logOf (bondTensor u b d e g i h)) =
      transpose K (projectSeries (logOf (tensor u b d e g i))) := by
    rw [bondTensor, raw_eq _ _ _ _ _ _ _ hh]
    exact project_normalized_log _ (tensor_constant u b d e g i) (constant_raw u b d e g i)
  refine ⟨ht, ?_⟩
  have hp (p : (Three K)⟦X⟧) (h : constantCoeff p = 1) :
      constantCoeff (projectSeries (logOf p)) = 0 := by
    apply projectSeries_const
    exact constantCoeff_logOf (A:=Three K) (f:=p) h
  have hc := tensor_constant u b d e g i
  have hc' := constant_raw u b d e g i
  rw [normSeries, normSeries, ht, transpose_exp _ (hp _ hc)]
  rw [transpose_project]
  have he := transpose_log (R:=AxisRing K) (tensor u b d e g i) hc hc'
  erw [he]
  exact hp _ hc'

theorem bond_log (u b d e g i h : K) (hh : 2*h = 1) (m n : ℕ) :
    coeff m (coeff n (projectSeries (logOf (bondTensor u b d e g i h)))) =
      coeff n (ct3 (coeff m (logOf (tensor u b d e g i)))) := by
  rw [(bond_bridge _ _ _ _ _ _ _ hh).1, coeff_transpose, projectSeries, coeff_mk]

theorem bond_norm (u b d e g i h : K) (hh : 2*h = 1) (m n : ℕ) :
    coeff m (coeff n (normSeries (bondTensor u b d e g i h))) =
      coeff n (coeff m (normSeries (tensor u b d e g i))) := by
  rw [(bond_bridge _ _ _ _ _ _ _ hh).2, coeff_transpose]

end Turns.RepeatDegree
