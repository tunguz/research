import ThroatResult

/- The local equivalence test can use the full solid-torus atlas,
including the axes. Smooth local isometries in this atlas restrict to
the regular overlap. The converse existence implication uses the
global map with the matching profiles and periods. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace PC3461.Throat
open Global AdSGeometry Atlas

variable {a b : Space} {m n : ℕ} [NeZero m] [NeZero n] {q : (ZMod m)ˣ} {w : (ZMod n)ˣ}
    {s ψ t χ : ℝ} {x y : E} {f : E → E} {φ : Map q w}

def AtlasTest (a b : Space) (φ : Map q w) : Prop :=
  ∀ s ψ t χ : ℝ, s^2=1 → t^2=1 → ∀ (A : Filling a s) (B : Filling b t),
  ∀ x ∈ dom, project q s ψ x ∈ φ.source →
    ∀ f : E → E, ContinuousAt f x → f x ∈ dom → Represents q w φ s ψ t χ f x →
      ContDiffAt ℝ ∞ f x ∧ ∀ u, A.field x u = B.field (f x) (D f x u)

theorem disk_lift (src : project q s ψ x ∈ φ.source) (hx : x ∈ dom) (hy : y ∈ dom)
    (hit : project w t χ y = φ (project q s ψ x)) :
    ∃ g : E → E, ContinuousAt g x ∧ g x = y ∧ Represents q w φ s ψ t χ g x := by
  obtain ⟨i,hi,ei⟩ := Atlas.chart w t χ _ hy
  let K := φ ∘ project q s ψ
  have e : K x = i y := by rw [← ei]; exact hit.symm
  have ct : K x ∈ i.target := e.symm ▸ i.map_source hi
  have ck : ContinuousAt K x := (φ.continuousAt src).comp ((Atlas.chart q s ψ).continuousAt hx)
  refine ⟨i.symm ∘ K,(i.symm.continuousAt ct).comp ck,?_,?_⟩
  · rw [Function.comp_apply,e,i.left_inv hi]
  filter_upwards [ck.eventually (i.open_target.eventually_mem ct)] with z hz
  rw [ei]
  exact i.right_inv hz

theorem AtlasTest.lift_regular (fa : Full a) (fb : Full b) (ha : Twisted a) (hb : Twisted b)
    (iso : AtlasTest a b φ) (src : projection a q x ∈ φ.source) (hx : x ∈ band) (hy : y ∈ band)
    (hit : projection b w y = φ (projection a q x)) :
    ∃ g : E → E, ContDiffAt ℝ ∞ g x ∧ g x ∈ band ∧
      (∀ᶠ z in 𝓝 x, projection b w (g z) = φ (projection a q z)) ∧
      ∀ u, a.chart.g x u u = b.chart.g (g x) (D g x u) (D g x u) := by
  obtain ⟨s,ψ,hs,h1⟩ := covered (ang a x)
  obtain ⟨t,χ,ht,h2⟩ := covered (ang b y)
  obtain ⟨h3,e3⟩ := wrap_rep q h1
  obtain ⟨h4,e4⟩ := wrap_rep w h2
  obtain ⟨k,ck,ek,rep'⟩ := disk_lift (φ:=φ) (by rwa [e3]) h3 h4 (e4.trans (hit.trans (congrArg φ e3.symm)))
  have hk : k (wrap a s ψ x) ∈ dom := by rwa [ek]
  let A := resolve ha hs
  let B := resolve hb ht
  obtain ⟨sk,met⟩ := iso _ _ _ _ hs ht A B _ h3 (by rwa [e3]) k ck hk rep'
  have hw := wrap_smooth hx h1
  let l := k ∘ wrap a s ψ
  have sl : ContDiffAt ℝ ∞ l x := sk.comp x hw
  have hp : project w t χ (l x) = projection b w y := by rw [show l x = _ from ek,e4]
  have nz := (interior hb w ht χ hk).mp ⟨_,hy,hp.symm⟩
  have hc := Disk.slit nz
  let j := (Disk.cart (plane (l x))).arg
  let G := reg b t j χ
  have sg : ContDiffAt ℝ ∞ G (l x) := reg_smooth b t χ hc
  refine ⟨G ∘ l,sg.comp x sl,reg_band b ht j χ hk nz,?_,?_⟩
  · filter_upwards [wrap_near q hx h1,sl.continuousAt.eventually (opened.eventually_mem hk),
      hw.continuousAt.eventually rep'] with z hz hgz hz'
    change projection b w (reg b t j χ (l z)) = _
    rw [rep hb ht _ _ _ hgz,← hz.2]
    exact hz'
  intro u
  rw [wrap_pull A fa ha hs hx h1,met,B.regular fb ht χ hk nz hc]
  have de : D (G ∘ l) x u = D G (l x) (D k (wrap a s ψ x) (D (wrap a s ψ) x u)) :=
    DFunLike.congr_fun (((sg.differentiableAt (by simp)).hasFDerivAt.comp x
      ((sk.differentiableAt (by simp)).hasFDerivAt.comp x
        (hw.differentiableAt (by simp)).hasFDerivAt)).fderiv) u
  rw [de]
  rfl

theorem AtlasTest.restrict (fa : Full a) (fb : Full b) (ha : Twisted a) (hb : Twisted b)
    (iso : AtlasTest a b φ) : Throat.Preserves a b φ := by
  intro x hx src f cf hf e
  obtain ⟨g,sg,hg,rep',met⟩ := iso.lift_regular fa fb ha hb src hx hf e.self_of_nhds
  obtain ⟨l,_,et⟩ := transition hb cf sg.continuousAt hf hg
    ((e.and rep').mono (fun _ h => h.1.trans h.2.symm))
  have sm : ContDiffAt ℝ ∞ (fun z => shift (g z) l) x := sg.add contDiffAt_const
  have de : D f x = D g x := et.fderiv_eq.trans
    (((sg.differentiableAt (by simp)).hasFDerivAt).add_const (turn l)).fderiv
  refine ⟨(sm.congr_of_eventuallyEq et).of_le (by simp),Hom.polarize fa fb hx hf ?_⟩
  intro u
  rw [met,et.self_of_nhds,de]
  exact (translation fb hg l _ _).symm


theorem atlas_classification (q : (ZMod m)ˣ) (w : (ZMod n)ˣ) (X Y : ℝ)
    (fa : Full a) (fb : Full b) (ha : Twisted a) (hb : Twisted b) :
    (∃ φ : Map q w, Complete φ X Y ∧ AtlasTest a b φ) ↔
      m = n ∧ a.K = b.K ∧ ∃ u : ℝ, u^2 = 1 ∧ Same u a.G a.P a.Q b.G b.P b.Q ∧
        HEq w (if swap u then q⁻¹ else q) := by
  constructor
  · rintro ⟨φ,src,h⟩
    exact (Throat.classification q w X Y fa fb ha hb).mp ⟨φ,src,h.restrict fa fb ha hb⟩
  intro h
  obtain ⟨φ,iso⟩ := (Atlas.classification q w fa fb ha hb).mpr h
  exact ⟨φ.toOpenPartialHomeomorph,fun _ => trivial,
    fun s ψ t χ hs ht A B x hx _ => iso s ψ t χ hs ht A B x hx⟩

theorem atlas_existence (q : (ZMod m)ˣ) (w : (ZMod n)ˣ) (X Y : ℝ)
    (fa : Full a) (fb : Full b) (ha : Twisted a) (hb : Twisted b) :
    (∃ φ : Map q w, Complete φ X Y ∧ AtlasTest a b φ) ↔
    (∃ ψ : Spacetime q ≃ₜ Spacetime w, Atlas.Preserves a b q w ψ) :=
  (atlas_classification q w X Y fa fb ha hb).trans (Atlas.classification q w fa fb ha hb).symm

#print axioms disk_lift
#print axioms AtlasTest.lift_regular
#print axioms AtlasTest.restrict
#print axioms atlas_classification
#print axioms atlas_existence
end PC3461.Throat
end
