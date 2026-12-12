import AtlasRestriction
import HomConverse
import NonhomConverse

/- The isometry problem for full five-dimensional Lorentzian metrics
on the completed angular quotients. No action on the base, on torus
fibres, or on axis points is prescribed in the hypotheses. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace PC3461.Atlas
open Global AdSGeometry

variable {a b : Space} {m n : ℕ} [NeZero m] [NeZero n] {q : (ZMod m)ˣ} {w : (ZMod n)ˣ}
    {s ψ t χ : ℝ} {x : E} {f : E → E} {φ : Spacetime q ≃ₜ Spacetime w}

theorem Preserves.symm (fa : Full a) (fb : Full b) (ha : Twisted a) (hb : Twisted b)
    (iso : Preserves a b q w φ) : Preserves b a w q φ.symm :=
  extend fb fa hb ha (((overlap_iff fa fb ha hb).mp iso).symm fa fb ha hb)

theorem Preserves.bij (fa : Full a) (fb : Full b) (ha : Twisted a) (hb : Twisted b)
    (iso : Preserves a b q w φ) (hs : s^2=1) (ht : t^2=1) (hx : x ∈ dom)
    (cf : ContinuousAt f x) (hf : f x ∈ dom) (h : Represents q w φ s ψ t χ f x) :
    Function.Bijective (D f x) := by
  obtain ⟨g,cg,eg,g'⟩ := Atlas.lift (φ:=φ.symm) hf hx
    ((φ.eq_symm_apply).mpr h.self_of_nhds.symm)
  have eg' : g (f x) ∈ dom := by rwa [eg]
  have df := (iso s ψ t χ hs ht (resolve ha hs) (resolve hb ht) x hx f cf hf h).1
  have dg := (iso.symm fa fb ha hb t χ s ψ ht hs (resolve hb ht) (resolve ha hs) _ hf g cg eg' g').1
  obtain ⟨i,hi,e⟩ := chart q s ψ _ hx
  have co := cg.comp cf
  have gn : g ∘ f =ᶠ[𝓝 x] id := by
    have hit : (g ∘ f) x ∈ i.source := by rwa [Function.comp_apply,eg]
    filter_upwards [i.open_source.eventually_mem hi,co.eventually (i.open_source.eventually_mem hit),
      h,cf.eventually g'] with y hy hy' h1 h2
    apply i.injOn hy' hy
    rw [← e,Function.comp_apply,h2,h1,φ.symm_apply_apply]
  have e' := ((dg.differentiableAt (by simp)).hasFDerivAt.comp x
    (df.differentiableAt (by simp)).hasFDerivAt).unique
    ((hasFDerivAt_id (𝕜:=ℝ) x).congr_of_eventuallyEq gn)
  have inj : Function.Injective (D f x) := by
    intro u z l
    exact (DFunLike.congr_fun e' u).symm.trans
      ((congrArg (D g (f x)) l).trans (DFunLike.congr_fun e' z))
  exact ⟨inj,LinearMap.surjective_of_injective (f := (D f x).toLinearMap) inj⟩

theorem varying_maps (fa : Full a) (fb : Full b) (ha : Twisted a) (hb : Twisted b)
    (vary : Varying a) :
    Preserves a b q w φ ↔
    m = n ∧ a.K = b.K ∧ ∃ (c d u : ℝ) (θ : LensTorus.Torus), c ≠ 0 ∧ u^2 = 1 ∧
      Same u a.G a.P a.Q b.G b.P b.Q ∧ HEq w (if swap u then q⁻¹ else q) ∧
      ∀ V R z, φ (V,R,orbit q z) =
        (c*V+d,R/c,orbit w (rotateS θ (exchange (swap u) z))) :=
  (overlap_iff fa fb ha hb).trans (Nonhom.iff_normal fa fb ha hb vary)

theorem homogeneous_maps (fa : Full a) (fb : Full b) (ha : Twisted a) (hb : Twisted b)
    {μ : ℝ} (ma : Homogeneous a.K μ a.G a.P a.Q) (mb : Homogeneous b.K μ b.G b.P b.Q) :
    Preserves a b q w φ ↔
      ∃ (c d : ℝ) (U : Cone.Endo) (h : Cone.Unitary U 1), c ≠ 0 ∧
        ∀ (V R : ℝ) (z : S3), φ (V,R,orbit q z) = (c*V+d,R/c,Cone.descend w U h z) :=
  (overlap_iff fa fb ha hb).trans (Cone.iff_normal fa fb ha hb ma mb)

/-- Isometry classification including both homogeneous and varying
profiles. The sign reversing the interval and the operation on the
lens label must agree. -/
theorem classification (q : (ZMod m)ˣ) (w : (ZMod n)ˣ)
    (fa : Full a) (fb : Full b) (ha : Twisted a) (hb : Twisted b) :
    (∃ φ : Spacetime q ≃ₜ Spacetime w, Preserves a b q w φ) ↔
      m = n ∧ a.K = b.K ∧ ∃ u : ℝ, u^2 = 1 ∧ Same u a.G a.P a.Q b.G b.P b.Q ∧
        HEq w (if swap u then q⁻¹ else q) := by
  constructor
  · rintro ⟨φ,h⟩
    exact Cone.necessity ha hb ((overlap_iff fa fb ha hb).mp h)
  rintro ⟨rfl,kk,u,sg,same,lab⟩
  exact ⟨_,extend fa fb ha hb (sufficient fa fb ha hb kk sg same (eq_of_heq lab))⟩

/-- Realization and classification directly from the normalized scalar
models, in all solid-torus charts of all free cyclic quotients. -/
theorem fromModels {G P Q H R S : ℝ → ℝ} {K B : ℝ}
    (h : Model K G P Q) (l : Model B H R S) (hk : 0 < K) (hb : 0 < B) :
    ∃ om on' : ℝ → ℝ, om 0 = 0 ∧ on' 0 = 0 ∧
    let a := modelSpace h om
    let b := modelSpace l on'
    Full a ∧ Full b ∧ Twisted a ∧ Twisted b ∧
      ∀ (m n : ℕ) [NeZero m] [NeZero n] (q : (ZMod m)ˣ) (w : (ZMod n)ˣ),
      ((∃ φ : Spacetime q ≃ₜ Spacetime w, Preserves a b q w φ) ↔
        m = n ∧ K = B ∧ ∃ u : ℝ, u^2 = 1 ∧ Same u G P Q H R S ∧
          HEq w (if swap u then q⁻¹ else q)) := by
  obtain ⟨om,zo,fa,ta⟩ := realize h hk
  obtain ⟨on',zp,fb,tb⟩ := realize l hb
  exact ⟨om,on',zo,zp,fa,fb,ta,tb,fun _ _ _ _ q w => classification q w fa fb ta tb⟩

#print axioms Preserves.symm
#print axioms Preserves.bij
#print axioms varying_maps
#print axioms homogeneous_maps
#print axioms classification
#print axioms fromModels
end PC3461.Atlas
end
