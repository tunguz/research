import Comparison

/- Constant determinant-one changes of the two real Killing
generators, retaining the proper periods of the actual rods. -/
open Set Matrix BiaxialHorizon
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace PC3461.Polar

abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ
abbrev Vec := Fin 2 → ℝ
def change (M : Mat) (d : OrbitData) : OrbitData :=
  ⟨d.gamma, fun x => (Mᵀ*d.gram x*M) 0 0,
    fun x => (Mᵀ*d.gram x*M) 0 1, fun x => (Mᵀ*d.gram x*M) 1 1⟩

theorem gram (M : Mat) (d : OrbitData) (x : ℝ) :
    (change M d).gram x = Mᵀ*d.gram x*M := by
  ext i j
  fin_cases i <;> fin_cases j
  · rfl
  · rfl
  · simp [change,OrbitData.gram,Matrix.mul_apply,Fin.sum_univ_two]
    ring
  rfl

theorem rotate {e : Vec} (he : e ≠ 0) :
    ∃ M : Mat, M.det=1 ∧ ∀ i, M i 0=e i := by
  by_cases h : e 0 = 0
  · have k : e 1 ≠ 0 := fun hh => he (by ext i; fin_cases i <;> simp [h,hh])
    refine ⟨!![e 0,-(e 1)⁻¹;e 1,0],?_,by intro i; fin_cases i <;> rfl⟩
    simp [Matrix.det_fin_two,k]
  refine ⟨!![e 0,0;e 1,(e 0)⁻¹],?_,by intro i; fin_cases i <;> rfl⟩
  simp [Matrix.det_fin_two,h]

variable {M : Mat} {d : OrbitData} {a b x : ℝ}

theorem determinant (h : M.det=1) (d : OrbitData) :
    (change M d).determinant = d.determinant := by
  have g (e : OrbitData) (x) : e.determinant x = (e.gram x).det := by
    simp [OrbitData.determinant,OrbitData.gram,Matrix.det_fin_two,sq]
  funext x
  rw [g,g,gram,det_mul,det_mul,det_transpose,h,mul_one,one_mul]

theorem norm (M : Mat) (d : OrbitData) (u : Vec) :
    (change M d).axisNormSquared u = d.axisNormSquared (M *ᵥ u) := by
  funext x
  simp only [OrbitData.axisNormSquared,gram,← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec]
  simp [Matrix.vecMul_transpose]

theorem smooth (M : Mat) (r : RegularSphericalData a b d) (i j : Fin 2) :
    ContDiffOn ℝ ∞ (fun x => (Mᵀ*d.gram x*M) i j) (Icc a b) := by
  have l := r.smooth_g11
  have m := r.smooth_g12
  have n := r.smooth_g22
  simp [Matrix.mul_apply,Fin.sum_univ_two,OrbitData.gram]
  fun_prop

#print axioms gram
#print axioms rotate
#print axioms determinant
#print axioms norm
end PC3461.Polar
end
