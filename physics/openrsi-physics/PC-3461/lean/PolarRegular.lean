import PolarBasis

/- Determinant-one changes preserve all of the axis tests, including
the two factors of the conical condition separately. -/
open Set Matrix BiaxialHorizon
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace PC3461.Polar
variable {M : Mat} {d : OrbitData} {a b x : ℝ}

theorem multiply (h : M.det=1) (u : Vec) : M *ᵥ (M⁻¹ *ᵥ u) = u := by
  rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (h ▸ isUnit_one),one_mulVec]

theorem area (M : Mat) (u v : Vec) :
    (M *ᵥ u) 0*(M *ᵥ v) 1-(M *ᵥ u) 1*(M *ᵥ v) 0 = M.det*(u 0*v 1-u 1*v 0) := by
  simp [Matrix.mulVec_apply_eq_sum,Fin.sum_univ_two,Matrix.det_fin_two]
  ring

theorem positive (h : M.det=1) (hd : 0<d.determinant x) (hg : 0<d.g11 x) :
    0 < (change M d).g11 x := by
  have e : d.g11 x*(change M d).g11 x =
      (d.g11 x*M 0 0+d.g12 x*M 1 0)^2+d.determinant x*(M 1 0)^2 := by
    simp [change,OrbitData.gram,OrbitData.determinant,Matrix.mul_apply,Fin.sum_univ_two]
    ring
  apply pos_of_mul_pos_right _ hg.le
  rw [e]
  by_cases hm : M 1 0 = 0
  · have k : M 0 0 ≠ 0 := fun hh => by simp [Matrix.det_fin_two,hh,hm] at h
    simpa [hm] using sq_pos_of_ne_zero (mul_ne_zero hg.ne' k)
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hd (sq_pos_of_ne_zero hm))

theorem trace (h : M.det=1) (hd : d.determinant x = 0) (hg : 0<d.g11 x+d.g22 x) :
    0 < (change M d).g11 x + (change M d).g22 x := by
  have col (i : Fin 2) :
      (d.g11 x+d.g22 x)*(Mᵀ*d.gram x*M) i i =
      (d.g11 x*M 0 i+d.g12 x*M 1 i)^2+(d.g12 x*M 0 i+d.g22 x*M 1 i)^2 := by
    simp [OrbitData.gram,Matrix.mul_apply,Fin.sum_univ_two]
    unfold OrbitData.determinant at hd
    linear_combination ((M 0 i)^2+(M 1 i)^2)*hd
  apply pos_of_mul_pos_right _ hg.le
  change 0 < _*((Mᵀ*d.gram x*M) 0 0+(Mᵀ*d.gram x*M) 1 1)
  rw [mul_add,col,col]
  by_contra! he
  have each (u v w t : ℝ) (e : u^2+v^2+(w^2+t^2) ≤ 0) :
      u = 0 ∧ v = 0 ∧ w = 0 ∧ t = 0 := by
    refine ⟨?_,?_,?_,?_⟩ <;> apply sq_eq_zero_iff.mp <;>
      nlinarith [sq_nonneg u,sq_nonneg v,sq_nonneg w,sq_nonneg t]
  obtain ⟨e₁,e₂,e₃,e₄⟩ := each _ _ _ _ he
  apply hg.ne'
  rw [Matrix.det_fin_two] at h
  linear_combination M 1 1*e₁ - M 1 0*e₃ + M 0 0*e₄ - M 0 1*e₂ - (d.g11 x+d.g22 x)*h

theorem axis (h : M.det=1) (hd : d.determinant x = 0) {u : Vec} (hu : RegularAxis a b x d u) :
    RegularAxis a b x (change M d) (M⁻¹ *ᵥ u) := by
  refine ⟨trace h hd hu.positive_trace,?_,?_⟩
  · rw [gram,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,multiply h,hu.collapses,
      Matrix.mulVec_zero]
  rw [determinant h,norm,multiply h]
  exact hu.no_conical_defect

theorem regular (h : M.det=1) (r : RegularSphericalData a b d) :
    RegularSphericalData a b (change M d) := by
  refine ⟨r.interval_nonempty,r.smooth_gamma,smooth M r 0 0,smooth M r 0 1,
    smooth M r 1 1,r.gamma_positive,?_,?_,?_,?_⟩
  · intro t ht
    obtain ⟨g,e⟩ := r.angular_positive t ht
    rw [determinant h]
    exact ⟨positive h e g,e⟩
  · rw [determinant h]
    exact r.determinant_zero
  · rw [determinant h]
    exact r.simple_zeros
  obtain ⟨u,v,hu,hv,ne⟩ := r.independent_axes
  refine ⟨_,_,axis h r.determinant_zero.1 hu,axis h r.determinant_zero.2 hv,?_⟩
  rw [area,Matrix.det_nonsing_inv,h,Ring.inverse_one,one_mul]
  exact ne

#print axioms multiply
#print axioms trace
#print axioms axis
#print axioms regular
end PC3461.Polar
end
