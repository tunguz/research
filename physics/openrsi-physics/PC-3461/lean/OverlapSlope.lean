import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/- OVERLAP_SLOPE.md. Raw disk jets, entropy projection, gradient
variation and the existence of a normalized degree-one lift are analytic
or geometric inputs. No convexity assumption on the oval. -/
open Set Filter Topology Metric
set_option autoImplicit false
noncomputable section
namespace PC3461.Projection.Overlap

/-- Cauchy's bound for the rescaled disk without any boundary regularity. -/
theorem cauchy {f : ℂ → ℂ} {M : ℝ} (hd : DifferentiableOn ℂ f (ball 0 1))
    (hb : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ M) (n : ℕ) :
    ‖iteratedDeriv n f 0‖ ≤ n.factorial * M := by
  have ht : Tendsto (fun r : ℝ => ‖iteratedDeriv n f 0‖ * r^n) (𝓝[<] 1)
      (𝓝 ‖iteratedDeriv n f 0‖) := by
    have hc : Continuous (fun r : ℝ => ‖iteratedDeriv n f 0‖ * r^n) :=
      continuous_const.mul (continuous_id.pow n)
    simpa using hc.continuousWithinAt (s := Iio (1 : ℝ)) (x := 1) |>.tendsto
  apply le_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with r hr
  have hs := closedBall_subset_ball (x := (0 : ℂ)) hr.2
  apply (le_div_iff₀ (pow_pos hr.1 n)).mp
  exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr.1
    (hd.mono (closure_ball_subset_closedBall.trans hs)).diffContOnCl
    (fun z hz => hb z (hs (sphere_subset_closedBall hz)))

/-- f is the restricted remainder after disk substitution and division
by R². The chain rule gives jet with D normalized by R and a = p/d. -/
structure Disk (M : ℝ) (h : ℂ) : Prop where
  witness : ∃ f : ℂ → ℂ, ∃ a D : ℂ, DifferentiableOn ℂ f (ball 0 1) ∧
    (∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ M) ∧ ‖a‖ ≤ 44/100 ∧ 1-(44/100)^2 ≤ ‖D‖ ∧
    D^2*h = iteratedDeriv 2 f 0 + 2*a*deriv f 0

theorem Disk.bound {M : ℝ} {h : ℂ} (H : Disk M h) :
    (1-(44/100)^2)^2 * ‖h‖ ≤ 2*(1+44/100)*M := by
  obtain ⟨f,a,D,hd,hb,ha,hD,jet⟩ := H.witness
  have h₁ : ‖deriv f 0‖ ≤ M := by simpa using cauchy hd hb 1
  have h₂ : ‖iteratedDeriv 2 f 0‖ ≤ 2*M := by
    simpa [Nat.factorial] using cauchy hd hb 2
  calc
    _ ≤ ‖D^2*h‖ := by
      rw [norm_mul,norm_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hD 2) (norm_nonneg _)
    _ ≤ ‖iteratedDeriv 2 f 0‖ + ‖2*a*deriv f 0‖ := by rw [jet]; exact norm_add_le ..
    _ ≤ 2*M + 2*(44/100)*M := by
      rw [norm_mul,norm_mul,Complex.norm_ofNat]
      exact add_le_add h₂ (mul_le_mul (by linarith only [ha]) h₁ (norm_nonneg _) (by norm_num))
    _ = _ := by ring

theorem angular {h : ℂ} (H : Disk 3 h) : ‖h‖ + 6 < 193/10 := by
  linarith only [H.bound]

theorem slopeBound {h : ℂ} (H : Disk (41/10) h) : ‖h‖ < 182/10 := by
  linarith only [H.bound]

/-- Pointwise hypotheses at an alignment. The parameters s and z are
the tangent components, G and J the gradient norms, B the central
slope norm, C the negative angular second derivative, and ω the signed
turning speed of the slope gradient. The estimates involving A and L
are the mean value and Hessian comparisons for any uniform disk bounds. -/
structure Alignment (s z G J B C ω : ℝ) : Prop where
  unit : s^2+z^2 = 1
  regular : 0 < G
  linear : 115/100 < B
  angularControl : ∀ A : ℝ, (∀ h : ℂ, Disk 3 h → ‖h‖+6 ≤ A) →
    G ≤ 62/1000000+(140+A)*(22/10000) ∧
    30*z^2-2*(751/100)*(55/1000)-A ≤ C
  slopeControl : ∀ L : ℝ, (∀ h : ℂ, Disk (41/10) h → ‖h‖ ≤ L) →
    B-L*(22/10000) ≤ J ∧ B*|s| ≤ L*(22/10000) ∧ |ω| * J ≤ L

variable {s z G J B C ω : ℝ}

theorem direction (H : Alignment s z G J B C ω) :
    |s| < 4/100 ∧ 11/10 < J ∧ |ω| * J ≤ 182/10 := by
  obtain ⟨hj,hs,hw⟩ := H.slopeControl (182/10) (fun _ h => (slopeBound h).le)
  have hb := mul_le_mul_of_nonneg_right H.linear.le (abs_nonneg s)
  exact ⟨by linarith only [hs,hb], by linarith only [hj,H.linear], hw⟩

theorem curvature (H : Alignment s z G J B C ω) : 98/10 < C ∧ G < 353/1000 := by
  obtain ⟨hg,hc⟩ := H.angularControl (193/10) (fun _ h => (angular h).le)
  have hs := pow_le_pow_left₀ (abs_nonneg s) (direction H).1.le 2
  rw [sq_abs] at hs
  exact ⟨by linarith only [hs,H.unit,hc], by linarith only [hg]⟩

/-- The outward normal turns faster than the slope gradient even when
the angle is π. No bound on turning away from the two alignments is used. -/
theorem rotation (H : Alignment s z G J B C ω) : 0 < C/G - ω := by
  obtain ⟨_,hj,hw⟩ := direction H
  obtain ⟨hc,hg⟩ := curvature H
  have hm := mul_le_mul_of_nonneg_left hj.le (abs_nonneg ω)
  have hw' : ω < 17 := by linarith only [hm,hw,le_abs_self ω]
  apply sub_pos.mpr
  apply (lt_div_iff₀ H.regular).mpr
  linarith only [mul_lt_mul_of_pos_right hw' H.regular,hg,hc]

variable {a b q : ℝ} {θ : ℝ → ℝ}

/-- Continuous induction. A level where every hit is an upward crossing
cannot recur. The derivative need not be positive between the hits. -/
theorem noReturn (hc : Continuous θ) (hab : a < b) (ha : q ≤ θ a)
    (hd : ∀ x ∈ Icc a b, θ x = q → ∃ d : ℝ, 0 < d ∧ HasDerivAt θ d x) :
    q < θ b := by
  have step : ∀ x ∈ Icc a b, θ x = q → ∀ᶠ y in 𝓝[≠] x, 0 < slope θ x y := by
    intro x hx he
    obtain ⟨d,hp,h⟩ := hd x hx he
    exact h.tendsto_slope.eventually (lt_mem_nhds hp)
  have hn : Icc a b ⊆ {x | q ≤ θ x} := by
    apply ((isClosed_le continuous_const hc).inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsWithin ha
    rintro x ⟨hx,hxa,hxb⟩
    rcases (show q ≤ θ x from hx).eq_or_lt with he | hlt
    · have ev := (step x ⟨hxa,hxb.le⟩ he.symm).filter_mono (nhdsGT_le_nhdsNE x)
      filter_upwards [ev,self_mem_nhdsWithin] with y hy hxy
      exact he.le.trans ((slope_pos_iff_of_le (show x < y from hxy).le).mp hy).le
    · exact mem_nhdsWithin_of_mem_nhds ((hc.continuousAt.eventually (lt_mem_nhds hlt)).mono
        (fun _ h => h.le))
  apply (show q ≤ θ b from hn (right_mem_Icc.mpr hab.le)).lt_of_ne
  intro he
  have ev := (step b (right_mem_Icc.mpr hab.le) he.symm).filter_mono (nhdsLT_le_nhdsNE b)
  obtain ⟨x,hx,hy⟩ := (ev.and (Ioo_mem_nhdsLT hab)).exists
  rw [slope_comm] at hx
  exact ((slope_pos_iff_of_le hy.2.le).mp hx).not_ge
    (he.ge.trans (hn (Ioo_subset_Icc_self hy)))

/-- θ is a continuous real lift of the relative angle in units of π,
cut between the preceding anti-alignment and alignment. The positive
scale absorbs the units and the choice of regular parametrization. -/
structure Lift (θ : ℝ → ℝ) (a b : ℝ) : Prop where
  cont : Continuous θ
  interval : a < b
  cut : -1 < θ a ∧ θ a < 0
  degree : θ b = θ a + 2
  turn : ∀ x ∈ Icc a b, ∀ k : ℤ, θ x = k →
    ∃ s z G J B C ω r : ℝ, Alignment s z G J B C ω ∧
      0 < r ∧ HasDerivAt θ (r*(C/G-ω)) x

theorem Lift.cross (H : Lift θ a b) {x : ℝ} (hx : x ∈ Icc a b)
    {k : ℤ} (he : θ x = k) : ∃ d : ℝ, 0 < d ∧ HasDerivAt θ d x := by
  obtain ⟨_,_,_,_,_,_,_,_,ha,hr,hd⟩ := H.turn x hx k he
  exact ⟨_, mul_pos hr (rotation ha), hd⟩

theorem Lift.next (H : Lift θ a b) {x y : ℝ} (hx : a ≤ x) (hy : y ≤ b)
    (hxy : x < y) {k : ℤ} (he : (k:ℝ) ≤ θ x) : (k:ℝ) < θ y :=
  noReturn H.cont hxy he (fun _ ht => H.cross (Icc_subset_Icc hx hy ht))

/-- Exactly one meeting in each orientation and no other integer hit.
Here degree one is required but monotonicity of the lift is not. -/
theorem Lift.two (H : Lift θ a b) :
    ∃ x y : ℝ, a < x ∧ x < y ∧ y < b ∧ θ x = 0 ∧ θ y = 1 ∧
      ∀ t ∈ Icc a b, (∃ k : ℤ, θ t = k) ↔ t = x ∨ t = y := by
  obtain ⟨h₁,h₂⟩ := H.cut
  have h₃ : 1 < θ b := by linarith only [H.degree,h₁]
  have h₄ : θ b < 2 := by linarith only [H.degree,h₂]
  have iv := intermediate_value_Icc H.interval.le H.cont.continuousOn
  obtain ⟨x,hx,ex⟩ := iv (show (0:ℝ) ∈ Icc (θ a) (θ b) from
    ⟨h₂.le, by linarith only [h₃]⟩)
  obtain ⟨y,hy,ey⟩ := iv (show (1:ℝ) ∈ Icc (θ a) (θ b) from
    ⟨by linarith only [h₂],h₃.le⟩)
  have xy : x < y := by
    rcases lt_trichotomy x y with lt|eq|gt
    · exact lt
    · subst y
      linarith only [ex,ey]
    · have hs := H.next hy.1 hx.2 gt (k := 1) (by simpa using ey.ge)
      norm_num [ex] at hs
  refine ⟨x,y,hx.1.lt_of_ne (by rintro rfl; linarith only [h₂,ex]),xy,
    hy.2.lt_of_ne (by rintro rfl; linarith only [h₃,ey]),ex,ey,?_⟩
  intro t ht
  constructor
  · rintro ⟨k,hk⟩
    have lo : θ a ≤ k := by
      rcases ht.1.eq_or_lt with eq|lt
      · subst t; exact hk.le
      · by_contra! bad
        exact (H.next le_rfl ht.2 lt bad.le).ne hk.symm
    have hi : (k : ℝ) ≤ θ b := by
      rcases ht.2.eq_or_lt with eq|lt
      · subst t; exact hk.ge
      · exact (H.next ht.1 le_rfl lt hk.ge).le
    have kl : (-1:ℤ) < k := by exact_mod_cast h₁.trans_le lo
    have ku : k < (2:ℤ) := by exact_mod_cast hi.trans_lt h₄
    have uniq : ∀ p ∈ Icc a b, θ p = k → t = p := by
      intro p hp ep
      rcases lt_trichotomy t p with lt|eq|gt
      · exact False.elim ((H.next ht.1 hp.2 lt hk.ge).ne ep.symm)
      · exact eq
      · exact False.elim ((H.next hp.1 ht.2 gt ep.ge).ne hk.symm)
    rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl
    · left; exact uniq x hx (by simpa using ex)
    · right; exact uniq y hy (by simpa using ey)
  · rintro (rfl|rfl)
    · exact ⟨0,by simpa using ex⟩
    · exact ⟨1,by simpa using ey⟩

end PC3461.Projection.Overlap

#print axioms PC3461.Projection.Overlap.cauchy
#print axioms PC3461.Projection.Overlap.Disk.bound
#print axioms PC3461.Projection.Overlap.angular
#print axioms PC3461.Projection.Overlap.slopeBound
#print axioms PC3461.Projection.Overlap.direction
#print axioms PC3461.Projection.Overlap.curvature
#print axioms PC3461.Projection.Overlap.rotation
#print axioms PC3461.Projection.Overlap.noReturn
#print axioms PC3461.Projection.Overlap.Lift.cross
#print axioms PC3461.Projection.Overlap.Lift.next
#print axioms PC3461.Projection.Overlap.Lift.two
