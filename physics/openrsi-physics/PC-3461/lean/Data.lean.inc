/-- Orbit data reconstructed from the four scalar functions.
The determinant is D wherever P is nonzero. -/
def horizonData (G P D om : ℝ → ℝ) : OrbitData where
  gamma := G
  g11 := P
  g12 := fun x => P x * om x
  g22 := fun x => P x * (om x)^2 + D x / P x

theorem horizonData_det (G P D om : ℝ → ℝ) {x : ℝ} (hx : P x ≠ 0) :
    (horizonData G P D om).determinant x = D x := by
  simp only [horizonData, OrbitData.determinant]
  field_simp
  ring

