import PositiveGlobalPair

/-! The pullback of the pair fixes the affine warp up to a positive
constant. Comparing differentials forces a relation between the squared
norms of the orbit coordinate gradients. -/
open Set Filter Topology BiaxialHorizon
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace PC3461.PositiveGlobal

local notation "I" => Icc (-1:ℝ) 1
local notation "J" => Ioo (-1:ℝ) 1
variable {d e : OrbitData} {f : Point → Point} {p : Point}
  {Λ m a c n b k r : ℝ}

theorem warp_scale (hl : 0 < Λ)
    (rd : RegularSphericalData (-1) 1 d) (re : RegularSphericalData (-1) 1 e)
    (q : Positive.Profile Λ m a c d) (w : Positive.Profile Λ n b k e)
    (h : ∀ᶠ z in 𝓝 p, onChart d e f z) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ z in 𝓝 p, n + b*(f z).1 = r*(m+a*z.1) := by
  have hn := num_pos hl q
  have eq {y : Point} (hy : onChart d e f y) :
      (e.gamma (f y).1 / d.gamma y.1)^2 = numerator Λ n b k / numerator Λ m a c := by
    have hd := rd.gamma_positive _ (Ioo_subset_Icc_self hy.1)
    have he := re.gamma_positive _ (Ioo_subset_Icc_self hy.2.1)
    have t := invariant_eq rd re hy Λ
    rw [norm_formula rd q hy.1,norm_formula re w hy.2.1] at t
    rw [div_eq_div_iff (by positivity) (by positivity)] at t
    rw [div_pow,div_eq_div_iff (by positivity) hn.ne',mul_comm]
    exact t
  have pos {y : Point} (hy : onChart d e f y) : 0 < e.gamma (f y).1 / d.gamma y.1 :=
    div_pos (re.gamma_positive _ (Ioo_subset_Icc_self hy.2.1))
      (rd.gamma_positive _ (Ioo_subset_Icc_self hy.1))
  refine ⟨_,pos h.self_of_nhds,?_⟩
  filter_upwards [h] with z hz
  have hq := (sq_eq_sq₀ (pos hz).le (pos h.self_of_nhds).le).mp
    ((eq hz).trans (eq h.self_of_nhds).symm)
  have et := (div_eq_iff (rd.gamma_positive _ (Ioo_subset_Icc_self hz.1)).ne').mp hq
  rw [q.warp (Ioo_subset_Icc_self hz.1),w.warp (Ioo_subset_Icc_self hz.2.1)] at et
  exact et

def first : Point →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ _

theorem warp_derivative (hf : DifferentiableAt ℝ f p)
    (he : ∀ᶠ z in 𝓝 p, n+b*(f z).1 = r*(m+a*z.1)) (v : Point) :
    b * (fderiv ℝ f p v).1 = r*(a*v.1) := by
  have hd := (((first.hasFDerivAt.comp p hf.hasFDerivAt).const_smul b).const_add n)
  have hg := (((first.hasFDerivAt (x := p)).const_smul a).const_add m).const_smul r
  have eq := hd.unique (hg.congr_of_eventuallyEq he)
  exact congrArg (fun L : Point →L[ℝ] ℝ => L v) eq

def grad (d : OrbitData) (x : ℝ) : Point := (d.determinant x,0,0)
theorem grad_metric (hd : RegularSphericalData (-1) 1 d) {x : ℝ} (hx : x ∈ J) (u : Point) :
    metric d x (grad d x) u = u.1 := by
  have hn := (hd.angular_positive _ hx).2.ne'
  simp [grad,metric]
  field_simp

theorem radial_compare (rd : RegularSphericalData (-1) 1 d)
    (re : RegularSphericalData (-1) 1 e) (h : onChart d e f p) {u : ℝ}
    (hd : ∀ v, (fderiv ℝ f p v).1 = u*v.1) :
    e.determinant (f p).1 = u^2 * d.determinant p.1 := by
  obtain ⟨v,hv⟩ := h.2.2.2.1 (grad e (f p).1)
  have he := h.2.2.2.2.1 (grad d p.1) v
  rw [hv,grad_metric rd h.1] at he
  have sym (a b : Point) : metric e (f p).1 a b = metric e (f p).1 b a := by unfold metric; ring
  rw [sym,grad_metric re h.2.1,hd] at he
  have ht := hd v
  rw [hv,← he] at ht
  change _ = u * (u * d.determinant p.1) at ht
  rw [← mul_assoc,← pow_two] at ht
  exact ht

theorem chart_rigid (rd : RegularSphericalData (-1) 1 d) (re : RegularSphericalData (-1) 1 e)
    (q : Positive.Profile Λ m a c d) (w : Positive.Profile Λ n b k e)
    (h : ∀ᶠ z in 𝓝 p, onChart d e f z) {u v : ℝ} (hu : u ≠ 0)
    (he : ∀ᶠ z in 𝓝 p, (f z).1 = u*z.1+v) :
    v = 0 ∧ (u = 1 ∨ u = -1) ∧ ∀ x ∈ I, e.determinant (u*x+v) = d.determinant x := by
  have hx := h.self_of_nhds
  have h₁ : u*p.1+v ∈ J := he.self_of_nhds ▸ hx.2.1
  apply LensInterval.rigidity (interval_profile rd q) (interval_profile re w) hu hx.1 h₁
  have hc : Tendsto (fun t : ℝ => (t,p.2)) (𝓝 p.1) (𝓝 p) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [hc.eventually h,hc.eventually (eventually_eventually_nhds.mpr he)] with t ht hy
  rw [← show (f (t,p.2)).1 = u*t+v from hy.self_of_nhds]
  apply radial_compare rd re ht
  intro z
  have h₂ : ∀ᶠ y in 𝓝 (t,p.2), 0 + 1 * (f y).1 = 1 * (v+u*y.1) := by
    filter_upwards [hy] with y h' using by rw [h']; ring
  simpa using warp_derivative ht.2.2.1 h₂ z

#print axioms warp_scale
#print axioms warp_derivative
#print axioms radial_compare
#print axioms chart_rigid
end PC3461.PositiveGlobal
end
