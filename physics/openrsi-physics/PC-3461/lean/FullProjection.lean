import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/- The signed projection in FULL_PROJECTION.md, §2. Use (c,U) as
coordinates. Local test functions may differ from chart to chart. -/
open Set Filter Topology
set_option autoImplicit false
noncomputable section
namespace PC3461.Projection

abbrev Plane := ℝ × ℝ

def Fiber (S : Set Plane) (c : ℝ) (p : Plane) : Prop :=
  p ∈ S ∧ p.1 = c

/-- A simple analytic defining equation in a neighborhood of each shot. -/
def Transverse (S : Set Plane) : Prop :=
  ∀ p ∈ S, ∃ F : Plane → ℝ, AnalyticAt ℝ F p ∧
    fderiv ℝ F p (0,1) ≠ 0 ∧ ∀ᶠ q in 𝓝 p, (q ∈ S ↔ F q = 0)

/-- Compactness over a neighborhood of each direction in the given ray. -/
def ProperOver (S : Set Plane) (ray : Set ℝ) : Prop :=
  ∀ c ∈ ray, ∃ I ∈ 𝓝 c, IsCompact (S ∩ Prod.fst ⁻¹' I)

variable {S : Set Plane} {p : Plane} {ray : Set ℝ}

private theorem invertible (D : Plane →L[ℝ] ℝ) (h : D (0,1) ≠ 0) :
    ∃ i : Plane ≃L[ℝ] Plane, (ContinuousLinearMap.fst ℝ ℝ ℝ).prod D =
      i.toContinuousLinearMap := by
  let T := ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod D).toLinearMap
  have inj : Function.Injective T := by
    refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
    rintro ⟨x,y⟩ eq
    change (x,D (x,y)) = (0,0) at eq
    obtain ⟨rfl, hy⟩ := Prod.mk.inj eq
    have e : (0,y) = y • ((0,1) : Plane) := by simp
    rw [e,map_smul,smul_eq_mul] at hy
    simp [(mul_eq_zero.mp hy).resolve_right h]
  exact ⟨(LinearEquiv.ofBijective T
    ⟨inj, LinearMap.surjective_of_injective inj⟩).toContinuousLinearEquiv, rfl⟩

/-- The analytic implicit graph, including uniqueness among nearby shots. -/
theorem localGraph (tr : Transverse S) (hp : p ∈ S) :
    ∃ b : ℝ → Plane, AnalyticAt ℝ b p.1 ∧ b p.1 = p ∧
      (∀ᶠ d in 𝓝 p.1, Fiber S d (b d)) ∧
      ∀ᶠ q in 𝓝 p, q ∈ S → b q.1 = q := by
  obtain ⟨F,hF,hn,he⟩ := tr p hp
  let T := fun q : Plane => (q.1, F q)
  have hT : AnalyticAt ℝ T p := analyticAt_fst.prod hF
  obtain ⟨i, hi⟩ := invertible _ hn
  have fd : fderiv ℝ T p = i.toContinuousLinearMap :=
    ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).prodMk
      hF.differentiableAt.hasFDerivAt).fderiv.trans hi
  have hd : HasStrictFDerivAt T i.toContinuousLinearMap p :=
    fd ▸ hT.hasStrictFDerivAt
  let J := hd.toOpenPartialHomeomorph T
  have jp : p ∈ J.source := hd.mem_toOpenPartialHomeomorph_source
  let Z := fun c : ℝ => (c, (0 : ℝ))
  let b := J.symm ∘ Z
  have e : Z p.1 = J p := Prod.ext rfl ((he.self_of_nhds.mp hp).symm)
  have ep : b p.1 = p := by
    change J.symm (Z p.1) = p
    rw [e,J.left_inv jp]
  have hz : AnalyticAt ℝ Z p.1 := analyticAt_id.prod analyticAt_const
  have hb : AnalyticAt ℝ b p.1 := by
    have hj : AnalyticAt ℝ J.symm (Z p.1) := by
      rw [e]
      exact J.analyticAt_symm' (i := i) jp hT fd
    exact hj.comp hz
  refine ⟨b,hb,ep,?_,?_⟩
  · have ht : Z p.1 ∈ J.target := e.symm ▸ J.map_source jp
    have hc : Tendsto b (𝓝 p.1) (𝓝 p) := by
      have t : Tendsto b (𝓝 p.1) (𝓝 (b p.1)) := hb.continuousAt
      rw [ep] at t
      exact t
    filter_upwards [hz.continuousAt (J.open_target.mem_nhds ht), hc.eventually he]
      with d hd' he'
    have ee : ((b d).1, F (b d)) = (d, (0 : ℝ)) := J.right_inv hd'
    exact ⟨he'.mpr (Prod.mk.inj ee).2, (Prod.mk.inj ee).1⟩
  · filter_upwards [he,J.open_source.mem_nhds jp] with q hq hj
    intro h
    have eq : Z q.1 = J q := Prod.ext rfl ((hq.mp h).symm)
    change J.symm (Z q.1) = q
    rw [eq,J.left_inv hj]

/-- Properness excludes the appearance of new solutions outside any open
neighborhood of a fiber. This also applies to an empty fiber. -/
theorem confined (hcpt : ProperOver S ray) {c : ℝ} (hc : c ∈ ray)
    {O : Set Plane} (ho : IsOpen O) (h : ∀ q, Fiber S c q → q ∈ O) :
    ∀ᶠ d in 𝓝 c, ∀ q, Fiber S d q → q ∈ O := by
  obtain ⟨I,hI,hK⟩ := hcpt c hc
  let B := Prod.fst '' ((S ∩ Prod.fst ⁻¹' I) \ O)
  have hb : IsClosed B := ((hK.diff ho).image continuous_fst).isClosed
  have hv : c ∈ Bᶜ := by
    rintro ⟨q,⟨⟨hq,_⟩,hn⟩,he⟩
    exact hn (h q ⟨hq,he⟩)
  filter_upwards [hI,hb.isOpen_compl.mem_nhds hv] with d hd hn
  rintro q ⟨hq,rfl⟩
  by_contra ne
  exact hn ⟨q,⟨⟨hq,hd⟩,ne⟩,rfl⟩

private theorem oneOpen (tr : Transverse S) (hcpt : ProperOver S ray)
    {c : ℝ} (hc : c ∈ ray) (one : ∃! p, Fiber S c p) :
    ∀ᶠ d in 𝓝 c, ∃! p, Fiber S d p := by
  obtain ⟨p,⟨hp,rfl⟩,uniq⟩ := one
  obtain ⟨b,_,_,hb,hu⟩ := localGraph tr hp
  obtain ⟨O,hO,ho,hpO⟩ := eventually_nhds_iff.mp hu
  have allO : ∀ q, Fiber S p.1 q → q ∈ O := by
    intro q hq
    rw [uniq q hq]
    exact hpO
  filter_upwards [hb,confined hcpt hc ho allO] with d hd hall
  refine ⟨b d,hd,fun q hq => ?_⟩
  rw [← hq.2]
  exact (hO q (hall q hq) hq.1).symm

private theorem oneLimit (tr : Transverse S) (hcpt : ProperOver S ray)
    {c : ℝ} (hc : c ∈ ray) (freq : ∃ᶠ d in 𝓝 c, ∃! p, Fiber S d p) :
    ∃! p, Fiber S c p := by
  have ex : ∃ p, Fiber S c p := by
    by_contra hn
    have he := confined hcpt hc isOpen_empty (fun q hq => (hn ⟨q,hq⟩).elim)
    obtain ⟨d,⟨p,hp,_⟩,h⟩ := (freq.and_eventually he).exists
    exact h p hp
  obtain ⟨p,hp⟩ := ex
  refine ⟨p,hp,?_⟩
  intro q hq
  by_contra hn
  obtain ⟨a,ha,ea,fa,_⟩ := localGraph tr hq.1
  obtain ⟨b,hb,eb,fb,_⟩ := localGraph tr hp.1
  rw [hq.2] at ha ea fa
  rw [hp.2] at hb eb fb
  have ne := (ha.continuousAt.ne_iff_eventually_ne hb.continuousAt).mp
    (show a c ≠ b c by rwa [ea,eb])
  obtain ⟨d,one,hd,hd',hne⟩ :=
    (freq.and_eventually (fa.and (fb.and ne))).exists
  exact hne (one.unique hd hd')

/-- Degree one at one base direction propagates to the whole signed ray. -/
theorem oneShot (hr : IsPreconnected ray) (tr : Transverse S)
    (hcpt : ProperOver S ray) (base : ∃ c ∈ ray, ∃! p, Fiber S c p) :
    ∀ c ∈ ray, ∃! p, Fiber S c p := by
  let A := {c : ℝ | ∃! p, Fiber S c p}
  obtain ⟨c,hc,h⟩ := base
  have hit : (ray ∩ interior A).Nonempty :=
    ⟨c,hc,mem_interior_iff_mem_nhds.mpr (oneOpen tr hcpt hc h)⟩
  have lim : closure (interior A) ∩ ray ⊆ interior A := by
    rintro d ⟨hd,hdr⟩
    have freq : ∃ᶠ x in 𝓝 d, ∃! p, Fiber S x p :=
      mem_closure_iff_frequently.mp (closure_mono interior_subset hd : d ∈ closure A)
    exact mem_interior_iff_mem_nhds.mpr (oneOpen tr hcpt hdr (oneLimit tr hcpt hdr freq))
  exact fun _ hd => (show interior A ⊆ A from interior_subset)
    (hr.subset_of_closure_inter_subset isOpen_interior hit lim hd)

/-- The conditional global conclusion for an open ray. Its full solution
set is one analytic graph, hence connected when the ray is nonempty. -/
theorem signedGraph (hr : IsPreconnected ray) (ho : IsOpen ray)
    (tr : Transverse S) (hcpt : ProperOver S ray)
    (base : ∃ c ∈ ray, ∃! p, Fiber S c p) :
    ∃ b : ℝ → Plane, AnalyticOnNhd ℝ b ray ∧
      (∀ c ∈ ray, ∀ p, Fiber S c p ↔ p = b c) ∧
      IsConnected (S ∩ Prod.fst ⁻¹' ray) := by
  have u := oneShot hr tr hcpt base
  classical
  let b : ℝ → Plane := fun c => if h : c ∈ ray then (u c h).exists.choose else 0
  have hit (c : ℝ) (hc : c ∈ ray) : Fiber S c (b c) := by
    simp only [b,dite_eq_left hc]
    exact (u c hc).exists.choose_spec
  have unique (c : ℝ) (hc : c ∈ ray) (p : Plane) : Fiber S c p ↔ p = b c :=
    ⟨fun h => (u c hc).unique h (hit c hc), fun h => h.symm ▸ hit c hc⟩
  have an : AnalyticOnNhd ℝ b ray := by
    intro c hc
    obtain ⟨a,ha,_,fa,_⟩ := localGraph tr (hit c hc).1
    rw [(hit c hc).2] at ha fa
    apply ha.congr
    filter_upwards [fa,ho.mem_nhds hc] with d hd h
    exact (unique d h _).mp hd
  refine ⟨b,an,unique,?_⟩
  have eq : S ∩ Prod.fst ⁻¹' ray = b '' ray := by
    ext p
    constructor
    · rintro ⟨hp,h⟩
      exact ⟨p.1,h,((unique _ h p).mp ⟨hp,rfl⟩).symm⟩
    · rintro ⟨c,hc,rfl⟩
      exact ⟨(hit c hc).1,show (b c).1 ∈ ray by rwa [(hit c hc).2]⟩
  rw [eq]
  obtain ⟨c,hc,_⟩ := base
  exact (show IsConnected ray from ⟨⟨c,hc⟩,hr⟩).image b an.continuousOn

#print axioms signedGraph
end PC3461.Projection
end
