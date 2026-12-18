import PositiveGlobalMaps
import PositiveGlobalChart
import LensAxes

/-! The constructive comparison identifies the entire Gaussian null
quadratic form in regular coordinates. Its very same angular map
carries each regular collapsing generator to the target generator
up to sign, even when the warp normalizations differ. -/
open Set Matrix Filter Topology BiaxialHorizon
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace PC3461.PositiveGlobal
open LensAxes
local notation "I" => Icc (-1:ℝ) 1
local notation "J" => Ioo (-1:ℝ) 1
variable {d e : OrbitData} {Λ m a c n b k r u σ τ x : ℝ}

def angular (r σ τ : ℝ) : V →ₗ[ℝ] V where
  toFun v := ![r⁻¹*(v 0 - σ*τ*v 1),r*σ*v 1]
  map_add' v w := by ext i; fin_cases i <;> simp <;> ring
  map_smul' z v := by ext i; fin_cases i <;> simp <;> ring

def liftV (v : V) : Point := (0,v 0,v 1)

theorem along (v : V) :
    comparison r u σ τ (liftV v) = liftV (angular r σ τ v) := by
  simp [comparison_apply,liftV,angular]

theorem angular_surj (hr : 0 < r) (hs : σ^2 = 1) :
    Function.Surjective (angular r σ τ) := by
  intro y
  refine ⟨![r*y 0 + τ/r*y 1,σ/r*y 1],?_⟩
  ext i
  rcases sq_eq_one_iff.mp hs with H|H <;> rw [H] <;> fin_cases i <;>
    simp [angular] <;> field_simp <;> ring

theorem pair_smooth (rd : RegularSphericalData (-1) 1 d) (v w : V) :
    DifferentiableOn ℝ (fun z => pair d z v w) I := by
  have p := rd.smooth_g11.differentiableOn (by simp)
  have q := rd.smooth_g12.differentiableOn (by simp)
  have s := rd.smooth_g22.differentiableOn (by simp)
  simp [pair,OrbitData.gram,dotProduct,Matrix.mulVec_apply_eq_sum,Fin.sum_univ_two]
  fun_prop

theorem pair_lift (v w : V) :
    metric d x (liftV v) (liftV w) = pair d x v w := by
  simp [metric,liftV,pair,OrbitData.gram,dotProduct,Matrix.mulVec_apply_eq_sum,Fin.sum_univ_two]
  ring

theorem closed_pair (rd : RegularSphericalData (-1) 1 d) (re : RegularSphericalData (-1) 1 e)
    (h : Align r u d e) (hs : σ^2 = 1)
    (he : ∀ y ∈ J, e.g12 (u*y) = σ*d.g12 y + τ*d.g11 y) (v w : V) :
    EqOn (fun y => pair d y v w)
      ((fun y => pair e y (angular r σ τ v) (angular r σ τ w)) ∘ (fun y => u*y)) I := by
  have ho : EqOn (fun y => pair d y v w)
      ((fun y => pair e y (angular r σ τ v) (angular r σ τ w)) ∘ (fun y => u*y)) J := by
    intro y hy
    have eq := comparison_metric rd h hy hs (he _ hy) (liftV v) (liftV w)
    rw [along,along,pair_lift,pair_lift] at eq
    exact eq.symm
  exact ho.of_subset_closure (pair_smooth rd v w).continuousOn
    ((pair_smooth re _ _).continuousOn.comp (by fun_prop) (fun _ hy => unit_interval h.sign hy))
    Ioo_subset_Icc_self (by rw [closure_Ioo (by norm_num : (-1:ℝ) ≠ 1)])

theorem axis_slope {f g : ℝ → ℝ} (hu : u^2 = 1) (hx : x ∈ I)
    (hg : DifferentiableOn ℝ g I) (eq : EqOn f (g ∘ (fun y => u*y)) I) :
    derivWithin f I x = derivWithin g I (u*x)*u := by
  have hw : HasDerivAt (fun y => u*y) u x := by simpa using ((hasDerivAt_id' x).const_mul u)
  rw [derivWithin_congr eq (eq hx)]
  exact (((hg _ (unit_interval hu hx)).hasDerivWithinAt).comp x hw.hasDerivWithinAt
    (fun _ hy => unit_interval hu hy)).derivWithin (uniqueDiffOn_Icc (by norm_num) x hx)

#print axioms closed_pair


theorem transport_rods (rd : RegularSphericalData (-1) 1 d) (re : RegularSphericalData (-1) 1 e)
    (h : Align r u d e) (hs : σ^2 = 1)
    (he : ∀ y ∈ J, e.g12 (u*y) = σ*d.g12 y + τ*d.g11 y)
    (hx : x ∈ I) (v w : V) (hv : RegularAxis (-1) 1 x d v)
    (hw : RegularAxis (-1) 1 (u*x) e w) :
    angular r σ τ v = w ∨ angular r σ τ v = -w := by
  apply LensAxes.unique re (unit_interval h.sign hx) _ hw
  refine ⟨hw.positive_trace,?_,?_⟩
  · have hz (z : V) : dotProduct z ((e.gram (u*x)).mulVec (angular r σ τ v)) = 0 := by
      obtain ⟨y,rfl⟩ := angular_surj (τ := τ) h.pos hs z
      change pair e (u*x) _ _ = 0
      have tp := closed_pair rd re h hs he y v hx
      rw [Function.comp_apply] at tp
      rw [← tp]
      simp [pair,hv.collapses]
    ext i
    simpa using hz (Pi.single i 1)
  have pd := re.smooth_g11.differentiableOn (by simp)
  have qd := re.smooth_g12.differentiableOn (by simp)
  have sd := re.smooth_g22.differentiableOn (by simp)
  have dd : DifferentiableOn ℝ e.determinant I := (pd.mul sd).sub (qd.pow 2)
  have nd : DifferentiableOn ℝ (e.axisNormSquared (angular r σ τ v)) I :=
    pair_smooth re _ _
  have dl := axis_slope h.sign hx dd (f := d.determinant) (fun y hy => (h.radial y hy).symm)
  have nl := axis_slope h.sign hx nd (f := d.axisNormSquared v) (closed_pair rd re h hs he v v)
  have hdef := hv.no_conical_defect
  rw [dl,nl,mul_mul_mul_comm,←pow_two,h.sign,mul_one] at hdef
  exact hdef

/-- All of the comparison data refer to the same map. In particular
its action on the two circles is the restriction of its derivative. -/
theorem geometric_comparison
    (rd : RegularSphericalData (-1) 1 d) (re : RegularSphericalData (-1) 1 e)
    (q : Positive.Profile Λ m a c d) (w : Positive.Profile Λ n b k e)
    (hs : |a|/m = |b|/n) (ht : c/m = k/n) :
    ∃ (u : ℝ) (F : Point →L[ℝ] Point) (L : V ≃ₗ[ℝ] V), u^2 = 1 ∧
      Function.Bijective F ∧ (∀ y, (F y).1 = u*y.1) ∧
      (∀ v, F (liftV v) = liftV (L v)) ∧
      (∀ x ∈ J, ∀ (R dv dR : ℝ) (v : Point),
        normalized e k (u*x) R dv dR (F v) = normalized d c x R dv dR v) ∧
      (∀ x ∈ I, ∀ v z, RegularAxis (-1) 1 x d v → RegularAxis (-1) 1 (u*x) e z →
        L v = z ∨ L v = -z) := by
  obtain ⟨r,u,hr,hu,rfl,rfl,rfl⟩ := scaling q w hs ht
  have h := align rd q w hr hu
  obtain ⟨σ,τ,hσ,he⟩ := mixed rd q w h
  have hl := angular_surj (τ := τ) hr hσ
  let L := LinearEquiv.ofBijective (angular r σ τ) ⟨LinearMap.injective_iff_surjective.mpr hl,hl⟩
  let F := comparison r u σ τ
  have hf : Function.Surjective F := onto hr hu hσ
  have inj : Function.Injective F :=
    (LinearMap.injective_iff_surjective (f := F.toLinearMap)).mpr hf
  refine ⟨u,F,L,hu,⟨inj,hf⟩,fun _ => rfl,fun v => along v,?_,?_⟩
  · intro y hy R dv dR v
    have hh := Ioo_subset_Icc_self hy
    have hg := (rd.gamma_positive _ hh).ne'
    have eq : e.g11 (u*y) / e.gamma (u*y)^2 - r*c/e.gamma (u*y) =
        d.g11 y / d.gamma y^2 - c/d.gamma y := by
      rw [h.warp y hh,h.leading y hh]
      field_simp
    unfold F normalized
    rw [eq,comparison_metric rd h hy hσ (he _ hy),comparison_form rd h hy hσ (he _ hy)]
  intro y hy v z
  exact transport_rods rd re h hσ he hy v z

#print axioms transport_rods
#print axioms geometric_comparison
end PC3461.PositiveGlobal
end
