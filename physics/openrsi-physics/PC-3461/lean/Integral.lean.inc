/- The analytic input is separated from the geometric reconstruction.
Existence.lean.inc proves this proposition using the contraction map. -/
section
local notation "I" => Icc (-1 : ℝ) 1

def AnalyticExistence : Prop :=
  ∃ G Q w T : ℝ → ℝ, CenteredIntegrals G Q w T ∧
    ContDiffOn ℝ ∞ G I ∧ ContDiffOn ℝ ∞ Q I ∧ ContDiffOn ℝ ∞ w I ∧
    Q (-1) = 0 ∧ Q 1 = 0 ∧
    (∀ x ∈ I, |G x - 3/14| ≤ 0.0001) ∧ (∀ x ∈ I, 0.5 ≤ w x ∧ w x ≤ 1.5)

/-- Scalar fixed-point identities, regularity and the original ball bounds
suffice for all the exact hypotheses and a nonzero third derivative. -/
theorem witness_of_fixed_point (hex : AnalyticExistence) :
    ∃ d : OrbitData, RegularSphericalData (-1) 1 d ∧ VacuumEquations (-1) (-1) 1 d ∧
      iteratedDeriv 3 d.gamma 0 = d.gamma 0 / 10000 := by
  obtain ⟨G, Q, w, T, hc, cg, cq, cw, ql, qr, g, hw⟩ := hex
  have hi := centered_to_integrals G Q w T hc
  have h := restore_of_integrals G Q w T hi
  have bq := dirichlet_bounds h cq ql qr g
  have ht := restore_t_bound hi g hw (fun x hx => (bq x hx).1)
  have hg (x : ℝ) (hx : x ∈ I) : 0.21 < G x ∧ G x < 0.22 := by
    constructor <;> linarith [abs_le.mp (g x hx)]
  have h0 := bq 0 (by norm_num)
  have hq : |Q 0| ≤ 0.4 := by
    rw [abs_le]
    constructor <;> linarith [abs_le.mp h0.1]
  have hr : |deriv Q 0| ≤ 0.0006 := by
    have he : derivWithin Q I 0 = deriv Q 0 :=
      derivWithin_of_mem_nhds (Icc_mem_nhds (by norm_num) (by norm_num))
    simpa [he] using h0.2
  have hd := derivativeBounds hi cg hg hw hq hr ht
  exact profile_witness ⟨cg, cq, cw, hg, fun x hx => (hd x hx).1, fun x hx => (hd x hx).2,
    fun x hx => (bq x hx).1, fun x hx => (bq x hx).2⟩ h

/-- Conditional incompatibility with the exact benchmark target.
The premise is discharged in analytic_existence. -/
theorem fixed_point_refutes_target : AnalyticExistence → ¬ AffineTarget := by
  intro hex
  obtain ⟨_, reg, vac, center⟩ := witness_of_fixed_point hex
  exact contradicts_target reg vac center

#check fixed_point_refutes_target
#print axioms witness_of_fixed_point
#print axioms fixed_point_refutes_target
end
