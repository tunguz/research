import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/- ZERO_ATTACHMENT.md §§3,5. The field equations, boundary limits,
moment bounds and the retained interval matrix test are inputs. -/
open Set MeasureTheory
set_option autoImplicit false
noncomputable section
namespace PC3461.Projection.Zero

/-- Under K=0, the two fluxes have derivatives 4G−2 and 6G−2.
Their endpoint energy identities contradict strict decrease of T−Q'. -/
theorem obstruction (G T R : ℝ → ℝ)
    (ht : ContinuousOn T (Icc (-1) 1)) (hr : ContinuousOn R (Icc (-1) 1))
    (eq : ∀ x ∈ Ioo (-1:ℝ) 1, 0 < G x ∧
       HasDerivAt T (4*G x-2) x ∧ HasDerivAt R (6*G x-2) x)
    (left : 0 < R (-1)) (right : R 1 < 0)
    (el : T (-1)*(R (-1)-T (-1))=0) (er : T 1*(R 1-T 1)=0) : False := by
  have h : StrictAntiOn (T-R) (Icc (-1:ℝ) 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (ht.sub hr) ?_
    intro x hx
    rw [interior_Icc] at hx
    obtain ⟨h,h₁,h₂⟩ := eq x hx
    rw [(h₁.sub h₂).deriv]
    linarith only [h]
  have w := h (left_mem_Icc.mpr (by norm_num)) (right_mem_Icc.mpr (by norm_num))
    (by norm_num)
  simp only [Pi.sub_apply] at w
  rcases mul_eq_zero.mp el with l|l <;> rcases mul_eq_zero.mp er with r|r <;>
    linarith only [left,right,l,r,w]

def m : ℝ := 3/14
def b : ℝ := 5/14
def j₀ : ℝ := 1408/875
def ε : ℝ := 1/18000
def rem (v : ℝ) := Real.exp v - 1 - v
def entropy (f l : ℝ) := 3 * rem f + 2 * rem l + rem (-3*f-2*l)

variable {u t η f l : ℝ}

theorem logBound (hu : u ≤ 2/15) :
    0 ≤ Real.log (1-u) + u + 15/26*u^2 := by
  let D := fun x : ℝ => Real.log (1-x) + x + 15/26*x^2
  have hd (x : ℝ) (hx : x ≤ 2/15) :
      HasDerivAt D (x*(2-15*x)/(13*(1-x))) x := by
    have hp : 0 < 1-x := by linarith
    have a := ((hasDerivAt_id' x).const_sub 1).log hp.ne'
    convert (a.add (hasDerivAt_id' x)).add ((hasDerivAt_pow 2 x).const_mul (15/26)) using 1
    norm_num
    field_simp
    ring
  have hz : D 0 = 0 := by simp [D]
  change 0 ≤ D u
  rw [← hz]
  rcases le_total u 0 with h|h
  · have hm : AntitoneOn D (Iic 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Iic _)
        (fun x hx => (hd x (by linarith [mem_Iic.mp hx])).continuousAt.continuousWithinAt)
        (fun x hx => (hd x (by linarith [mem_Iic.mp (interior_subset hx)])).differentiableAt.differentiableWithinAt) ?_
      intro x hx
      have hh : x ≤ 0 := mem_Iic.mp (interior_subset hx)
      rw [(hd x (by linarith)).deriv]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg hh (by linarith)) (by linarith)
    exact hm h (mem_Iic.mpr le_rfl) h
  · have hm : MonotoneOn D (Icc 0 (2/15)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun x hx => (hd x hx.2).continuousAt.continuousWithinAt)
        (fun x hx => (hd x (interior_subset hx).2).differentiableAt.differentiableWithinAt) ?_
      intro x hx
      have hh : x ∈ Icc (0:ℝ) (2/15) := interior_subset hx
      rw [(hd x hh.2).deriv]
      exact div_nonneg (mul_nonneg hh.1 (by linarith [hh.2])) (by linarith [hh.2])
    exact hm ⟨le_rfl, by norm_num⟩ ⟨h, hu⟩ h

theorem dual (hu : u ≤ 2/15) (ht : 0 < t) :
    u * (t-1) ≤ t-1-Real.log t + 15/26*u^2 := by
  have hp : 0 < 1-u := by linarith
  have hd := Real.log_le_sub_one_of_pos (mul_pos hp ht)
  rw [Real.log_mul hp.ne' ht.ne'] at hd
  linarith only [hd,logBound hu]

theorem pointwise (f l : ℝ) :
    3 * (Real.exp f - 1)^2 / Real.exp f ≤ entropy f l := by
  have a := Real.add_one_le_exp (f+l)
  have c := Real.add_one_le_exp ((-3*f-2*l)+f)
  rw [Real.exp_add] at a c
  rw [div_le_iff₀ (Real.exp_pos f)]
  unfold entropy rem
  linarith only [a,c]

theorem retained (f l : ℝ) :
    Real.exp (-3*f-2*l)-1-Real.log (Real.exp (-3*f-2*l)) ≤ entropy f l := by
  rw [Real.log_exp]
  unfold entropy rem
  linarith only [Real.add_one_le_exp f, Real.add_one_le_exp l]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {S j T : Ω → ℝ}

/-- j is the centered multiplier and T = exp ζ. No regularity or
  boundedness of T beyond integrability is needed here. -/
structure Test (μ : Measure Ω) (S j T : Ω → ℝ) (η : ℝ) : Prop where
  pos : ∀ᵐ x ∂μ, 0 < T x
  boxed : ∀ᵐ x ∂μ, j x ≤ 3
  retained : ∀ᵐ x ∂μ, T x - 1 - Real.log (T x) ≤ S x
  iS : Integrable S μ
  iJ : Integrable j μ
  iT : Integrable T μ
  iProd : Integrable (fun x => j x * T x) μ
  iSq : Integrable (fun x => j x ^ 2) μ
  mean : (∫ x, j x ∂μ) = 0
  variance : (∫ x, j x ^ 2 ∂μ) ≤ 145/100
  flux : (∫ x, T x ∂μ) ≤ 10001/10000
  matrix : (∫ x, S x ∂μ) / 32 ≤ η * ((∫ x, j x * T x ∂μ) + j₀ * ∫ x, T x ∂μ)

theorem centered (A : Test μ S j T η) (hη : 0 ≤ η) (cap : η ≤ ε) :
    (∫ x, S x ∂μ) / 32 ≤ 172/100 * η := by
  let k := (15:ℝ)/26*800*ε*η
  have kp : 0 ≤ k := by unfold k ε; positivity
  have hk : η^2 ≤ ε*η := by simpa [sq] using mul_le_mul_of_nonneg_right cap hη
  have point : ∀ᵐ x ∂μ, η * (j x*T x - j x) ≤ (1/800)*S x + k*j x^2 := by
    filter_upwards [A.pos,A.boxed,A.retained] with x ht hj hs
    have h : 800*η*j x ≤ 2/15 := by
      unfold ε at cap
      linarith only [mul_le_mul_of_nonneg_left hj hη,cap]
    unfold k
    linarith only [dual h ht,hs,mul_le_mul_of_nonneg_right hk (sq_nonneg (j x))]
  have hm := integral_mono_ae ((A.iProd.sub A.iJ).const_mul η)
    ((A.iS.const_mul (1/800)).add (A.iSq.const_mul k)) point
  rw [integral_const_mul, integral_sub' A.iProd A.iJ,
    integral_add' (A.iS.const_mul (1/800)) (A.iSq.const_mul k),
    integral_const_mul, integral_const_mul,A.mean] at hm
  have he := mul_le_mul_of_nonneg_left A.variance kp
  have hf := mul_le_mul_of_nonneg_left A.flux hη
  have ha := A.matrix
  unfold j₀ at ha
  unfold k ε at hm he
  linarith only [ha,hf,he,hm,hη]

#print axioms obstruction
#print axioms logBound
#print axioms dual
#print axioms pointwise
#print axioms retained
#print axioms centered
end PC3461.Projection.Zero
