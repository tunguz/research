open Filter Topology

/-- An affine restriction on [a,b] determines the third derivative at
every interior point. No condition on the total function outside is used. -/
theorem affine_third_zero {a b x : ℝ} {G : ℝ → ℝ}
    (hx : x ∈ Ioo a b) (aff : ∃ u v : ℝ, EqOn G (fun t => u + v * t) (Icc a b)) :
    iteratedDeriv 3 G x = 0 := by
  obtain ⟨u, v, huv⟩ := aff
  have he : G =ᶠ[𝓝 x] (fun t => u + v * t) :=
    Filter.eventually_of_mem (Icc_mem_nhds hx.1 hx.2) (fun _ ht => huv ht)
  rw [he.iteratedDeriv_eq 3]
  have h1 : deriv (fun t : ℝ => u + v * t) = fun _ => v := by
    funext t
    rw [deriv_const_add, deriv_const_mul_id]
  rw [show 3 = 2 + 1 by rfl, iteratedDeriv_succ', h1]
  simp [iteratedDeriv_const]

/-- Every witness of the claimed kind refutes precisely the official
universal statement, with both signs and the original interval. -/
theorem contradicts_target {d : OrbitData}
    (regular : RegularSphericalData (-1) 1 d)
    (vacuum : VacuumEquations (-1) (-1) 1 d)
    (center : iteratedDeriv 3 d.gamma 0 = d.gamma 0 / 10000) :
    ¬ AffineTarget := by
  intro hyp
  have affine := hyp (-1) (-1) 1 d (by norm_num) regular vacuum
  have zero := affine_third_zero (x := 0) (by constructor <;> norm_num) affine
  have pos := regular.gamma_positive 0 (by constructor <;> norm_num)
  linarith

#print axioms affine_third_zero
#print axioms contradicts_target
