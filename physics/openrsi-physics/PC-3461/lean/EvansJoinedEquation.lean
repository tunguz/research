import EvansFieldEquation
import EvansGenericPath
import EvansJoined
import EvansLieChart
import EvansTransverse

/-! A radial solution defines an actual one-parameter family of metrics
on the open chart. Test all 25 Einstein equations by differentiating at
the background. Apply the result through the junction, in a common gauge. -/
open Matrix Finset Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section
namespace PC3461.Evans.Symbol

theorem regular_solution {u : ℝ} {J : ℝ → Jet} (hJ : isRadial u J) :
    RegularPath (solution u J) (fun p => p.w = u) where
  near p hw k := Eventually.of_forall fun z => (slide_w p k z).trans hw
  symm τ p ε := ⟨inverse_symm _ (generic_g_symm u J τ p ε), generic_d_symm u J τ p ε,
    generic_dd_symm u J τ p ε, generic_dd_comm u J τ p ε⟩
  dg τ p ε k hw := generic_g u J τ p ε k hJ hw
  ddg τ p ε k hw := generic_d u J τ p ε k hJ hw

/-- The definition uses only the coordinate metric and its derivatives. -/
def linearized (h : MetricField) (τ : ℝ) (p : Domain) : Prop :=
  ∀ i j, let F := fun ε : ℝ => Einstein (fun t q => background q + ε • h t q) i j τ p
         F 0 = 0 ∧ HasDerivAt F 0 0

def radialField (u : ℝ) (J : ℝ → Jet) : MetricField :=
  fun τ p => (solution u J τ p).field

theorem radial_field_equation {u : ℝ} {J : ℝ → Jet} (τ : ℝ) (p : Domain)
    (hJ : isRadial u J) (hw : p.w = u)
    (hc : constraintMatrix p.r u *ᵥ J p.r = 0) :
    linearized (radialField u J) τ p := by
  rw [← hw] at hc
  intro i j
  have h := regular_equation_near (regular_solution hJ) τ p hw i j
  exact ⟨h.eq_of_nhds.trans (background_vacuum _ i j),
    (full_vacuum (solution u J τ p) hc i j).congr_of_eventuallyEq h⟩

def joinedField (s : Rate) (a b g : Amplitude) :=
  radialField (w s) (joinedJet s a b g)

variable {s : Rate} {a b g : Amplitude}
  (hmatch : innerPlane s *ᵥ a + outerPlane s *ᵥ b + Junction.gauge (w s) *ᵥ g = 0)
  (τ : ℝ) (p : Domain)

include hmatch in
theorem joined_field_equation (hw : p.w = w s) :
    linearized (joinedField s a b g) τ p :=
  radial_field_equation τ p (fun _ hy => joinedJet_deriv hmatch hy) hw
    (joinedJet_constraints hmatch p.hr)

include hmatch in
theorem joined_inner (hy : p.r ≤ 1) :
    joinedField s a b g τ p = (response .inner s a τ p).field := by
  simp only [joinedField,radialField,solution,joinedJet_inner hmatch hy,response]

include hmatch in
theorem joined_outer (hw : p.w = w s) (hy : 1 ≤ p.r) (i j : Idx) :
    joinedField s a b g τ p i j =
      -(response .outer s b τ p).field i j - lie (displacement (w s) g) τ p i j := by
  have hv := displacement_deriv (w s) g p.hr
  have he : ∀ i, HasDerivAt (fun y => displacement (w s) g y i)
      ((L p.r p.w *ᵥ displacement (w s) g p.r) i / p.r) p.r := by
    rw [hw]
    exact hv
  rw [lie_eq _ τ p he]
  simp only [joinedField,radialField,solution,joinedJet_outer hmatch hy,response,
    Response.field,Matrix.of_apply,Response.weigh,Pi.sub_apply,Pi.neg_apply,mul_neg,
    mul_sub,sum_sub_distrib,sum_neg_distrib,hw]

theorem field_time (s : Rate) (a b g : Amplitude) (T : ℝ) (p : Domain) :
    joinedField s a b g (Real.sqrt (19/14) * T) p =
      Real.exp (s.val * T) • joinedField s a b g 0 p := by
  have hw : w s * (Real.sqrt (19/14) * T) = s.val * T := by
    rw [← mul_assoc,w,div_mul_cancel₀ _ (by positivity)]
  ext i j
  simp only [joinedField,radialField,solution,Response.field,Response.weigh,hw,
    Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,mul_zero,Real.exp_zero,one_mul]

#print axioms regular_solution
#print axioms radial_field_equation
#print axioms joined_field_equation
#print axioms joined_inner
#print axioms joined_outer
#print axioms field_time
end PC3461.Evans.Symbol
