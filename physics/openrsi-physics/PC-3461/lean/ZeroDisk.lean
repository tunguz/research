import ZeroEntropy
import Mathlib.Analysis.Complex.Schwarz

/- ZERO_DISK.md. Combine the integral estimate, the two-mode projection
and the Schwarz bound on the degree-46 Taylor remainder. -/
open Set MeasureTheory Metric Asymptotics
open scoped Topology
set_option autoImplicit false
noncomputable section
namespace PC3461.Projection.Zero

def W (x : ℝ) := (Real.exp x - 1)^2 / Real.exp x
def deviation (x : ℝ) := m * Real.exp x - m
def seed : ℝ := 3267/117649
def cutoff : ℝ := 6533637/235298000
def outer : ℝ := 197/1000
def captured : ℝ := 96/1000
def inner : ℝ := 2/100
def price : ℝ := 10^8 + 1

theorem warp (f : ℝ) (hg : m * Real.exp f ≤ 1) :
    (deviation f)^2 ≤ m * W f := by
  unfold deviation W
  rw [← mul_div_assoc, le_div_iff₀ (Real.exp_pos f)]
  have h : 0 < m := by norm_num [m]
  linarith only [mul_le_mul_of_nonneg_right hg
    (show 0 ≤ m * (Real.exp f - 1)^2 by positivity)]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {f l j T : Ω → ℝ} {η ρ σ K : ℝ}

theorem energy (A : Test μ (fun x => entropy (f x) (l x)) j T η)
    (hη : 0 ≤ η) (cap : η ≤ ε) (iw : Integrable (fun x => W (f x)) μ) :
    (∫ x, W (f x) ∂μ) ≤ 32 * (172/100) * η / 3 := by
  have hh := integral_mono_ae (iw.const_mul 3) A.iS (by
    filter_upwards with x
    dsimp only [W]
    rw [← mul_div_assoc]
    exact pointwise (f x) (l x))
  rw [integral_const_mul] at hh
  linarith only [hh,centered A hη cap]

/-- The variance about the actual mean is at most the moment about m. -/
theorem smallVariance (A : Test μ (fun x => entropy (f x) (l x)) j T η)
    (hη : 0 ≤ η) (cap : η ≤ ε) (iw : Integrable (fun x => W (f x)) μ)
    (idv : Integrable (fun x => (deviation (f x))^2) μ)
    (positive : ∀ᵐ x ∂μ, m * Real.exp (f x) ≤ 1)
    (var : σ^2 ≤ ∫ x, (deviation (f x))^2 ∂μ) :
    |σ| < 3/200 := by
  have hh := integral_mono_ae idv (iw.const_mul m) (by
    filter_upwards [positive] with x hx
    exact warp (f x) hx)
  rw [integral_const_mul] at hh
  have hw := energy A hη cap iw
  unfold m at hh
  unfold ε at cap
  apply (sq_lt_sq₀ (abs_nonneg _) (by norm_num)).mp
  rw [sq_abs]
  linarith only [hh,hw,cap,var]

/-- Cauchy–Schwarz with the actual two-mode polynomial, scaled by b. -/
theorem radius (A : Test μ (fun x => entropy (f x) (l x)) j T η)
    (hη : 0 ≤ η) (cap : η ≤ ε) (iw : Integrable (fun x => W (f x)) μ)
    {h u : ℝ} (mean : h ≤ 165/1000) (moment : u ≤ 3*(68/1000))
    (cs : b^2*ρ^2 ≤ (1+b*(h+u)) * ∫ x, W (f x) ∂μ) : ρ < captured := by
  have nw : 0 ≤ ∫ x, W (f x) ∂μ := integral_nonneg fun x => by unfold W; positivity
  have de := mul_le_mul_of_nonneg_right (add_le_add mean moment) nw
  have hw := energy A hη cap iw
  unfold b at cs
  unfold ε at cap
  unfold captured
  by_contra! bad
  have sq := (sq_le_sq₀ (by norm_num) (by linarith only [bad])).mpr bad
  linarith only [sq,de,cs,hw,cap]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Γ P : E → ℂ} {x : E}

structure Chart (Γ P : E → ℂ) : Prop where
  analytic : DifferentiableOn ℂ Γ (ball 0 outer)
  polynomial : DifferentiableOn ℂ P (ball 0 outer)
  origin : Γ 0 = P 0
  taylor : (fun z => Γ z - P z) =o[𝓝 0] (fun z => ‖z‖^46)
  size : ∀ z ∈ ball 0 outer, ‖Γ z‖ ≤ 10^8
  cost : ∀ z ∈ ball 0 outer, ‖P z‖ ≤ 1

theorem schwarz (h : Chart Γ P) (hx : ‖x‖ ≤ captured) :
    ‖Γ x - P x‖ ≤ price * (‖x‖/outer)^47 := by
  let F := fun z => Γ z - P z
  have hd : DifferentiableOn ℂ F (ball 0 outer) := h.analytic.sub h.polynomial
  have hf : F 0 = 0 := by simp [F,h.origin]
  have hm : MapsTo F (ball 0 outer) (closedBall (F 0) price) := by
    intro z hz
    rw [mem_closedBall,hf,dist_zero_right]
    exact (norm_sub_le (Γ z) (P z)).trans (add_le_add (h.size z hz) (h.cost z hz))
  have ht : (fun z => F z - F 0) =o[𝓝 0] (fun z => ‖z - 0‖^46) := by
    simp only [hf,sub_zero]
    exact h.taylor
  have hb : x ∈ ball 0 outer := by
    rw [mem_ball,dist_zero_right]
    exact hx.trans_lt (by norm_num [captured,outer])
  have he := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO hd hm ht hb
  rw [hf,dist_zero_right,dist_zero_right] at he
  exact he

/-- The sum of absolute higher-degree terms, divided by radius squared,
  is at most L. The last inequality is checked in zero_disk.py. -/
def Jet (P : E → ℂ) (x : E) : Prop :=
  ∃ L : ℝ, (P x).re ≤ (-32/10+L)*‖x‖^2 ∧
    L + price/outer^47 * captured^45 ≤ 2/10

theorem barrier (h : Chart Γ P) (hx : ‖x‖ ≤ captured) (jet : Jet P x) :
    (Γ x).re ≤ -3*‖x‖^2 := by
  obtain ⟨L,hp,hl⟩ := jet
  have hr := (Complex.re_le_norm (Γ x-P x)).trans (schwarz h hx)
  rw [Complex.sub_re,div_pow,← mul_div_assoc] at hr
  have e : price*‖x‖^47/outer^47 = price/outer^47*‖x‖^45*‖x‖^2 := by ring
  rw [e] at hr
  have hn : 0 ≤ price / outer^47 := by unfold price outer; positivity
  have hs := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg x) hx 45) hn
  linarith only [hp,hr,mul_le_mul_of_nonneg_right hs (sq_nonneg ‖x‖),
    mul_le_mul_of_nonneg_right hl (sq_nonneg ‖x‖)]

theorem annulus (h : Chart Γ P) (hx : ‖x‖ ≤ captured) (jet : Jet P x)
    (value : (Γ x).re = (K/seed-1)/b^2) (hk : cutoff ≤ K) : ‖x‖ < inner := by
  have hi := barrier h hx jet
  rw [value] at hi
  unfold cutoff at hk
  unfold seed b at hi
  norm_num at hi
  field_simp at hi
  by_contra! bad
  unfold inner at bad
  have hsq := (sq_le_sq₀ (by norm_num) (norm_nonneg x)).mpr bad
  linarith only [hi,hsq,hk]

theorem capture (A : Test μ (fun y => entropy (f y) (l y)) j T η)
    (hη : 0 ≤ η) (cap : η ≤ ε) (iw : Integrable (fun y => W (f y)) μ)
    {a u : ℝ} (mean : a ≤ 165/1000) (moment : u ≤ 3*(68/1000))
    (cs : b^2*‖x‖^2 ≤ (1+b*(a+u)) * ∫ y, W (f y) ∂μ)
    (h : Chart Γ P) (jet : Jet P x)
    (value : (Γ x).re = (K/seed-1)/b^2) (hk : cutoff ≤ K) : ‖x‖ < inner :=
  annulus h (radius A hη cap iw mean moment cs).le jet value hk

#print axioms warp
#print axioms energy
#print axioms smallVariance
#print axioms radius
#print axioms schwarz
#print axioms barrier
#print axioms annulus
#print axioms capture
end PC3461.Projection.Zero
