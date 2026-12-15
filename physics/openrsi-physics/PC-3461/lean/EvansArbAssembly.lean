import EvansArbFamily
import EvansEndFamily
import Mathlib.Topology.UniformSpace.HeineCantor

/-! The two normalized end equations give continuous data at the handoff
to ordinary panels. The remaining initial inputs are trial polynomials and
their residuals. No initial error or contraction budget is assumed. -/
open Set
open scoped BoundedContinuousFunction
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace PC3461.Evans.Arb
open Volterra

private abbrev Full := Icc (0:ℝ) 1

private theorem poly_joint {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {A : Rate → Fin n → E} (h : ∀ i, Continuous fun s => A s i) :
    Continuous (fun p : Rate × Full => Horizon.poly (A p.1) p.2.val) :=
  continuous_finsetSum _ fun i _ =>
    ((continuous_subtype_val.comp continuous_snd).pow i.val).smul ((h i).comp continuous_fst)

/-- The supremum norm is over (0,1]. Uniform continuity of the extended
quotient on the compact rectangle controls all positive t at once. -/
theorem quotient_cont (b : Side) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (A : Rate → Fin n → E) (h : ∀ i, Continuous fun s => A s i)
    (Z : Rate → J →ᵇ E)
    (hz : ∀ s t, Z s t = Horizon.divided (fun x => f b s x.val) (A s) t) :
    Continuous Z := by
  let H := fun p : Rate × Full => (f b p.1 p.2.val)⁻¹ • Horizon.poly (A p.1) p.2.val
  have hc : Continuous H :=
    ((poly_joint (A := den b) (den_cont b)).inv₀
      (fun p => (zero_lt_one.trans_le (f_bound b p.1 p.2.property.1)).ne')).smul
        (poly_joint h)
  have hu := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hc)
  apply Metric.continuous_iff.mpr
  intro s ε he
  obtain ⟨δ,hd,hδ⟩ := hu (ε/2) (half_pos he)
  refine ⟨δ,hd,fun r hr => lt_of_le_of_lt ?_ (half_lt_self he)⟩
  apply (BoundedContinuousFunction.dist_le (half_pos he).le).mpr
  intro t
  let t' : Full := ⟨t.val,t.property.1.le,t.property.2⟩
  rw [hz, hz]
  exact (hδ (a := (r,t')) (b := (s,t')) (by simpa [Prod.dist_eq] using hr)).le

/-- The data still needed per column. The number of residual coefficients
is fixed across the bracket but the residual values may vary with rate. -/
structure PolynomialInput (b : Side) where
  l : ℕ
  R : Rate → Fin l → Horizon.Jet
  T : Rate → ℝ → Horizon.Jet
  hT : ∀ s, Differentiable ℝ (T s)
  hR : ∀ s, Horizon.Residual (generator b s) (speed b) (index b)
    (fun t => f b s t.val) (C b s) (R s) (T s)
  contT : Continuous (fun s => T s 1)
  contR : ∀ i, Continuous fun s => R s i

variable {b : Side}

def PolynomialInput.trial (p : PolynomialInput b) (s : Rate) : Trial b s where
  m := 17
  l := p.l
  f := fun t => f b s t.val
  hf := f_cont b s
  hf1 := fun t => f_bound b s t.property.1.le
  C := C b s
  R := p.R s
  T := p.T s
  hT := p.hT s
  hR := p.hR s
  hC := mass_bound b s

def PolynomialInput.family (p : PolynomialInput b) : Family b where
  p := p.trial
  hT := p.contT
  hD := quotient_cont b (C b) (C_cont b) _ (by cases b <;> intros <;> rfl)
  hg := quotient_cont b p.R p.contR _ (by cases b <;> intros <;> rfl)

theorem PolynomialInput.continuous (p : PolynomialInput b) :
    Continuous (fun s => (p.trial s).endValue) := p.family.terminal_cont

#print axioms quotient_cont
#print axioms PolynomialInput.family
#print axioms PolynomialInput.continuous
end PC3461.Evans.Arb
