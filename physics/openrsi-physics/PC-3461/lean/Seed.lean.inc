/-- A genuine solution for the unchanged hypotheses. This is the homogeneous
point of the proposed family, with zero amplitude and constant gamma. -/
theorem homogeneous_seed :
    ∃ d : OrbitData, RegularSphericalData (-1) 1 d ∧
      VacuumEquations (-1) (-1) 1 d ∧ d.gamma = (fun _ => 3/14) := by
  let G : ℝ → ℝ := fun _ => 3/14
  let Z : ℝ → ℝ := fun _ => 0
  let Q : ℝ → ℝ := fun x => 5/14*(1-x^2)
  let R : ℝ → ℝ := fun x => -5/7*x
  have dq (x : ℝ) : HasDerivAt Q (R x) x := by
    refine ((((hasDerivAt_id' x).pow 2).const_sub 1).const_mul (5/14)).congr_deriv ?_
    norm_num [R]
    ring
  have eq (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) :
      derivWithin Q (Icc (-1) 1) x = R x :=
    (dq x).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (by norm_num : (-1:ℝ)<1) x hx)
  have j : Reduction.Jet G Z Z Q R Z := by
    refine ⟨contDiffOn_const, contDiffOn_const, contDiffOn_const, ?_, ?_,
      contDiffOn_const, ?_, ?_, ?_, ?_, ?_, ?_, fun x _ => dq x, ?_, ?_⟩
    · unfold Q
      fun_prop
    · unfold R
      fun_prop
    · intros
      norm_num [G]
    · intro x hx
      have hp := mul_pos (sub_pos.mpr hx.2) (sub_pos.mpr hx.1)
      unfold Q
      nlinarith
    · norm_num [Q]
    · intro x _
      exact hasDerivAt_const x (3/14)
    · intro x _
      exact hasDerivAt_const x 0
    · intro x _
      simpa [Z] using hasDerivAt_const x (0 : ℝ)
    · intro x _
      refine ((hasDerivAt_id' x).const_mul (-5/7)).congr_deriv ?_
      norm_num [G]
    · intro x _
      simpa [Z] using hasDerivAt_const x (0 : ℝ)
  have sl : 0 < derivWithin Q (Icc (-1) 1) (-1) := by
    rw [eq (-1) (by norm_num)]
    norm_num [R]
  have sr : derivWithin Q (Icc (-1) 1) 1 < 0 := by
    rw [eq 1 (by norm_num)]
    norm_num [R]
  have r : ∀ x ∈ Icc (-1 : ℝ) 1, |R x| < 0.72 := by
    intro x hx
    unfold R
    rw [abs_lt]
    constructor <;> linarith [hx.1, hx.2]
  obtain ⟨d, eg, reg, vac⟩ := reconstruct j (by norm_num [Q]) sl sr
    (by intros; norm_num [G]) (by intros; norm_num [Z]) (by intros; norm_num [Z]) r
    (by intros; norm_num [Reduction.Jet.P, Reduction.pVal, Z, G])
  exact ⟨d, reg, vac, eg⟩

#print axioms homogeneous_seed
