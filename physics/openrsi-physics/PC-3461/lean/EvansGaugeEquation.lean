import EvansGaugeDerivatives
import EvansCovariance
import EvansCutoff

/-! Equation in the entire exterior including the interval on which the
gauge varies. No assumptions about a gauge-invariance theorem enter. -/
open Matrix Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
namespace PC3461.Evans.Symbol

def gauged (u : ℝ) (J : ℝ → Jet) (V : VectorProfile) (ε : ℝ) : MetricField :=
  fun τ p => mixedMetric (solution u J τ p) (gaugeResponse V τ p) ε

def moved (u : ℝ) (J : ℝ → Jet) (V : VectorProfile) (τ : ℝ) (p : Domain) (ε : ℝ) :=
  mixedPath (solution u J τ p) (gaugeResponse V τ p) ε

def alongMove (u : ℝ) (J : ℝ → Jet) (V : VectorProfile) (τ : ℝ) (p : Domain)
    (ε : ℝ) (k : Idx) (z : ℝ) :=
  moved u J V (advance τ k z) (slide p k z) ε

section
variable {u : ℝ} {J : ℝ → Jet} {V : VectorProfile} (hJ : isRadial u J)
    (hV : ContDiffOn ℝ ∞ V (Ioi 0)) (τ : ℝ) (p : Domain) (ε : ℝ) (hw : p.w = u)
include hJ hV hw

theorem moved_g (k i j : Idx) :
    HasDerivAt (fun z => (alongMove u J V τ p ε k z).g i j)
      ((moved u J V τ p ε).d k i j) 0 :=
  (generic_g u J τ p ε k hJ hw i j).add ((gauge_deriv hV τ p i j k).const_mul ε)

theorem moved_d (k l i j : Idx) :
    HasDerivAt (fun z => (alongMove u J V τ p ε k z).d l i j)
      ((moved u J V τ p ε).dd k l i j) 0 :=
  (generic_d u J τ p ε k hJ hw l i j).add ((gauge_second hV τ p i j k l).const_mul ε)

theorem moved_gamma (i j l : Idx) :
    Christoffel (gauged u J V ε) i j l τ p = (moved u J V τ p ε).gamma i j l := by
  have he (k a b : Idx) : partialAt k (fun t q => gauged u J V ε t q a b) τ p =
      (moved u J V τ p ε).d k a b := (moved_g hJ hV τ p ε hw k a b).deriv
  simp only [Christoffel,he,Tensor.gamma,Tensor.up,add5_real]
  rfl

theorem moved_gamma_deriv (hu : IsUnit (gauged u J V ε τ p)) (k i j l : Idx) :
    HasDerivAt (fun z => Christoffel (gauged u J V ε) i j l
      (advance τ k z) (slide p k z)) ((moved u J V τ p ε).gammaD k i j l) 0 := by
  have hz : alongMove u J V τ p ε k 0 = moved u J V τ p ε := by
    rw [alongMove,slide_zero,advance_zero]
  have h := Tensor.gamma_deriv hz hu (fun _ => rfl)
    (moved_g hJ hV τ p ε hw k) (moved_d hJ hV τ p ε hw k) i j l
  apply h.congr_of_eventuallyEq
  exact Eventually.of_forall fun z =>
    moved_gamma hJ hV _ _ ε ((slide_w p k z).trans hw) i j l

theorem moved_einstein (hu : IsUnit (gauged u J V ε τ p)) (i j : Idx) :
    Einstein (gauged u J V ε) i j τ p =
      mixedVacuum (solution u J τ p) (gaugeResponse V τ p) i j ε := by
  have hs : (moved u J V τ p ε).Symm := mixed_symm _ _ _
  have hd (k l a b : Idx) : partialAt k (Christoffel (gauged u J V ε) l a b) τ p =
      (moved u J V τ p ε).gammaD k l a b :=
    (moved_gamma_deriv hJ hV τ p ε hw hu k l a b).deriv
  change _ = (moved u J V τ p ε).vacuum (1/2) 4 i j
  rw [Tensor.standard hs]
  simp only [Einstein,Ricci,hd,moved_gamma hJ hV τ p ε hw,Tensor.ric]
  rfl

theorem vacuum_with_displacement (hc : constraintMatrix p.r u *ᵥ J p.r = 0) (i j : Idx) :
    let F := fun ε => Einstein (gauged u J V ε) i j τ p
    F 0 = 0 ∧ HasDerivAt F 0 0 := by
  have he : (fun ε => Einstein (gauged u J V ε) i j τ p) =ᶠ[𝓝 (0:ℝ)]
      mixedVacuum (solution u J τ p) (gaugeResponse V τ p) i j := by
    filter_upwards [mixed_unit (solution u J τ p) (gaugeResponse V τ p)] with e hu
    exact moved_einstein hJ hV τ p e hw hu i j
  rw [← hw] at hc
  have hm := mixed_vacuum (solution u J τ p) (gaugeResponse V τ p) rfl hc i j
  exact ⟨he.eq_of_nhds.trans hm.1,hm.2.congr_of_eventuallyEq he⟩

end

theorem cutoff_metric (s : Rate) (a b g : Amplitude) (ε : ℝ) :
    (fun t p => background p + ε • cutoffField s a b g t p) =
    gauged (w s) (joinedJet s a b g) (cutDisplacement (displacement (w s) g)) ε := by
  funext t p
  ext i j
  simp only [gauged,mixedMetric,Response.pencil,Matrix.add_apply,Matrix.smul_apply,
    gaugeField_eq (cutDisplacement_smooth s g),cutoffField,of_apply,smul_eq_mul,
    mul_add,← add_assoc]
  rfl

theorem cutoff_equation {s : Rate} {a b g : Amplitude} (h : GrowingField s a b g)
    (τ : ℝ) (p : Domain) (hw : p.w = w s) :
    kerrEquation (cutoffField s a b g) τ p := by
  rw [kerr_equation_iff]
  intro i j
  simp only [cutoff_metric]
  exact vacuum_with_displacement (fun _ hy => joinedJet_deriv h.matched hy)
    (cutDisplacement_smooth s g) τ p hw (joinedJet_constraints h.matched p.hr) i j

theorem cutoff_solves {s : Rate} {a b g : Amplitude} (h : GrowingField s a b g) :
    solvesEinstein (chartLift s (cutoffField s a b g)) :=
  (solves_iff s _).mpr (cutoff_equation h)

#print axioms moved_einstein
#print axioms vacuum_with_displacement
#print axioms cutoff_metric
#print axioms cutoff_equation
#print axioms cutoff_solves
end PC3461.Evans.Symbol
