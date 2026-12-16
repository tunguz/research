import PositiveGlobalCompare

/-! The two dimensionless parameters are complete invariants of
interior horizon-pair germs. The constructive direction uses one
linear map on the entire open interval times the angular cover.
It makes no assumption about which period lattice is used. -/
open Set Filter Topology BiaxialHorizon
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace PC3461.PositiveGlobal
local notation "J" => Ioo (-1:ℝ) 1

variable {d e : OrbitData} {Λ m a c n b k r u σ τ x : ℝ}

def comparison (r u σ τ : ℝ) : Point →L[ℝ] Point :=
  let angles : Point →L[ℝ] ℝ × ℝ := ContinuousLinearMap.snd ℝ ℝ _
  let p := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp angles
  let q := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp angles
  (u • first).prod ((r⁻¹ • (p - (σ*τ) • q)).prod ((r*σ) • q))

theorem comparison_apply (y : Point) :
    comparison r u σ τ y = (u*y.1,r⁻¹*(y.2.1 - σ*τ*y.2.2),r*σ*y.2.2) := rfl

theorem onto (hr : 0 < r) (hu : u^2 = 1) (hs : σ^2 = 1) :
    Function.Surjective (comparison r u σ τ) := by
  intro y
  refine ⟨(u*y.1,r*y.2.1 + τ/r*y.2.2,σ/r*y.2.2),?_⟩
  rw [comparison_apply]
  simp only [← mul_assoc,← pow_two,hu,one_mul]
  rcases sq_eq_one_iff.mp hs with hh|hh <;> rw [hh] <;> ext <;> dsimp <;> field_simp <;> ring

theorem comparison_metric (rd : RegularSphericalData (-1) 1 d) (h : Align r u d e)
    (hx : x ∈ J) (hs : σ^2 = 1) (he : e.g12 (u*x) = σ*d.g12 x + τ*d.g11 x)
    (v w : Point) :
    metric e (u*x) (comparison r u σ τ v) (comparison r u σ τ w) = metric d x v w := by
  have hr := h.pos.ne'
  have hh := Ioo_subset_Icc_self hx
  have h22 : e.g22 (u*x) = _ := (eq_div_iff (pow_ne_zero 2 hr)).mpr
    ((mul_comm _ _).trans (lower rd h hx hs he))
  have hv : u*v.1*(u*w.1) = v.1*w.1 := by rw [mul_mul_mul_comm,←pow_two,h.sign,one_mul]
  simp only [comparison_apply,metric,h.radial x hh,h.leading x hh,h22,he,hv]
  rcases sq_eq_one_iff.mp hs with H|H <;> rw [H] <;> field_simp <;> ring

theorem comparison_form (rd : RegularSphericalData (-1) 1 d) (h : Align r u d e)
    (hx : x ∈ J) (hs : σ^2 = 1) (he : e.g12 (u*x) = σ*d.g12 x + τ*d.g11 x)
    (v : Point) :
    form e (u*x) (comparison r u σ τ v) = form d x v := by
  have hr := h.pos.ne'
  have hh := Ioo_subset_Icc_self hx
  have hg := (rd.gamma_positive x hh).ne'
  have hh' : (fun y => e.gamma (u*y)) =ᶠ[𝓝 x] fun y => r*d.gamma y := by
    filter_upwards [Icc_mem_nhds hx.1 hx.2] with y hy using h.warp y hy
  have hd := hh'.deriv_eq
  rw [deriv_comp_mul_left,smul_eq_mul,deriv_const_mul_field] at hd
  have hv : e.hRadial (u*x) * (u*v.1) = d.hRadial x * v.1 := by
    unfold OrbitData.hRadial
    rw [h.warp x hh]
    field_simp
    linear_combination -v.1*hd
  simp [form,comparison_apply,hv,OrbitData.hAngular,OrbitData.gram,h.leading x hh,
    he,h.warp x hh]
  rcases sq_eq_one_iff.mp hs with H|H <;> rw [H] <;> field_simp <;> ring

theorem comparison_exists (rd : RegularSphericalData (-1) 1 d)
    (q : Positive.Profile Λ m a c d) (w : Positive.Profile Λ n b k e)
    (hs : |a|/m = |b|/n) (ht : c/m = k/n) :
    ∃ F : Point →L[ℝ] Point, ∀ z : Point, z.1 ∈ J → onChart d e F z := by
  obtain ⟨r,u,hr,hu,rfl,rfl,rfl⟩ := scaling q w hs ht
  have h := align rd q w hr hu
  obtain ⟨σ,τ,hσ,he⟩ := mixed rd q w h
  let F := comparison r u σ τ
  refine ⟨F,?_⟩
  intro z hz
  refine ⟨hz,unit_open hu hz,F.hasFDerivAt.differentiableAt,?_⟩
  rw [F.hasFDerivAt.fderiv]
  exact ⟨onto hr hu hσ,comparison_metric rd h hz hσ (he _ hz),
    comparison_form rd h hz hσ (he _ hz)⟩

theorem local_iff (hl : 0 < Λ)
    (rd : RegularSphericalData (-1) 1 d) (re : RegularSphericalData (-1) 1 e)
    (q : Positive.Profile Λ m a c d) (w : Positive.Profile Λ n b k e) :
    (∃ (f : Point → Point) (p : Point), ∀ᶠ z in 𝓝 p, onChart d e f z) ↔
      |a|/m = |b|/n ∧ c/m = k/n := by
  constructor
  · rintro ⟨f,p,h⟩
    have H := local_parameters hl rd re q w h
    exact ⟨H.1,H.2.1⟩
  rintro ⟨hs,ht⟩
  obtain ⟨F,H⟩ := comparison_exists rd q w hs ht
  refine ⟨F,(0,0,0),?_⟩
  have hp : ContinuousAt (fun z : Point => z.1) (0,0,0) := continuous_fst.continuousAt
  filter_upwards [hp.eventually (isOpen_Ioo.mem_nhds (by norm_num : (0:ℝ) ∈ J))]
    with z hz using H z hz

#print axioms comparison_exists
#print axioms local_iff
end PC3461.PositiveGlobal
end
