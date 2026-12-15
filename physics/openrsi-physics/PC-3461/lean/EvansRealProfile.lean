import EvansCoverMap
import EvansDescendPartial
import EvansPeriodicChart

/-! Descend a C¹ function on a real coordinate patch and its differential.
Outside the patch the values are unused and can be chosen to be zero. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
namespace PC3461.Evans.Geometry
open Symbol

variable {d : ℝ} {f : RealChart → ℝ}

def phaseProfile (hc : ContinuousOn f (realPatch d)) (hp : periodicOn d f)
    (t τ μ : ℝ) : Profile := by
  by_cases h : t ∈ Ioo (0:ℝ) d ∧ μ ∈ Ioo (-1:ℝ) 1
  · refine ⟨fun a => f (phasePoint t τ μ (Function.surjInv cover_surjective a)),
      cover_quotient.continuous_iff.mpr ?_⟩
    have he : (fun a => f (phasePoint t τ μ (Function.surjInv cover_surjective a))) ∘ cover =
        f ∘ phasePoint t τ μ :=
      funext fun a => hp t h.1 τ μ h.2 _ a (Function.surjInv_eq cover_surjective _)
    rw [he]
    refine hc.comp_continuous ?_ (fun _ => h)
    apply continuous_pi
    intro i
    fin_cases i <;> simp only [phasePoint] <;> fun_prop
  exact 0

theorem profile_cover (hc : ContinuousOn f (realPatch d)) (hp : periodicOn d f)
    {t τ μ : ℝ} (ht : t ∈ Ioo (0:ℝ) d) (hm : μ ∈ Ioo (-1:ℝ) 1) (a : ℝ × ℝ) :
    phaseProfile hc hp t τ μ (cover a) = f (phasePoint t τ μ a) := by
  rw [phaseProfile,dite_eq_left (And.intro ht hm)]
  exact hp t ht τ μ hm _ a (Function.surjInv_eq cover_surjective _)

theorem profile_out (hc : ContinuousOn f (realPatch d)) (hp : periodicOn d f)
    {t : ℝ} (ht : t ∉ Ioo (0:ℝ) d) (τ μ : ℝ) :
    phaseProfile hc hp t τ μ = 0 := by
  rw [phaseProfile,dite_eq_right (fun h => ht h.1)]

variable (hf : ContDiffOn ℝ 1 f (realPatch d)) (hp : periodicOn d f)

def gradProfile (hf : ContDiffOn ℝ 1 f (realPatch d)) (hp : periodicOn d f) (v : RealChart) :=
  phaseProfile ((hf.continuousOn_fderiv_of_isOpen (realPatch_open d) le_rfl).clm_apply
    (continuousOn_const (c := v))) (periodic_gradient hf hp v)

include hf hp in
theorem grad_cover (v : RealChart) {t τ μ : ℝ} (ht : t ∈ Ioo (0:ℝ) d)
    (hm : μ ∈ Ioo (-1:ℝ) 1) (a : ℝ × ℝ) :
    gradProfile hf hp v t τ μ (cover a) = fderiv ℝ f (phasePoint t τ μ a) v :=
  profile_cover _ _ ht hm a

include hf in
theorem partial_line (v : RealChart) {F D : ℝ → Profile} {r : ℝ}
    (X : ℝ → (ℝ × ℝ) → RealChart)
    (hX : ∀ z a, HasDerivAt (fun u => X u a) v z)
    (hc : Continuous (fun p : ℝ × (ℝ × ℝ) => X p.1 p.2))
    (he : ∀ᶠ z in 𝓝 r, ∀ a, X z a ∈ realPatch d ∧ F z (cover a) = f (X z a) ∧
      D z (cover a) = fderiv ℝ f (X z a) v) :
    Partial F (D r) r := by
  refine phase_partial cover_surjective cover_product_open (fun z a => D z a)
    (fun _ => rfl) ?_ ?_
  · filter_upwards [eventually_eventually_nhds.mpr he] with z hz
    intro a
    rw [(hz.self_of_nhds a).2.2]
    have h := (hf.differentiableOn one_ne_zero).differentiableAt
      ((realPatch_open d).mem_nhds (hz.self_of_nhds a).1)
    exact (h.hasFDerivAt.comp_hasDerivAt z (hX z a)).congr_of_eventuallyEq
      (hz.mono fun u hu => (hu a).2.1)
  intro a
  have h := ((hf.continuousOn_fderiv_of_isOpen (realPatch_open d) le_rfl).clm_apply
    (continuousOn_const (c := v))).continuousAt
      ((realPatch_open d).mem_nhds (he.self_of_nhds a).1)
  apply (h.comp (x := (r,a)) hc.continuousAt).congr_of_eventuallyEq
  exact (continuous_fst.continuousAt.eventually he).mono fun p ht => (ht p.2).2.2

#print axioms profile_cover
#print axioms grad_cover
#print axioms partial_line
end PC3461.Evans.Geometry
