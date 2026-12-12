import AdSJet
import AdSThird
import AdSChange

/- Second metric pullback derivative, followed by tensor naturality.
The pointwise curvature calculation takes no preservation assumption. -/
open Filter Topology Set
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 4096
noncomputable section
namespace PC3461.AdSJet
open AdSGeometry AdSNormal LensBoost

set_option synthInstance.maxHeartbeats 500000
attribute [local instance] iF iF' iG iG'

private abbrev Map₁ := E →L[ℝ] E
private abbrev Map₂ := E →L[ℝ] Map₁
local instance iH : NormedAddCommGroup Map₁ := inferInstance
local instance iH' : NormedSpace ℝ Map₁ := inferInstance
local instance iJ : NormedAddCommGroup Map₂ := inferInstance
local instance iJ' : NormedSpace ℝ Map₂ := inferInstance

variable {a b : Chart} {x : E} {s : Set E} {f : E → E}

theorem second (h : AdSGeometry.Isometry a b s f) (hx : x ∈ s)
    (hb : Smooth b (f x)) (hf : ContDiffAt ℝ 3 f x) (u p i j : E) :
    let y := f x
    let L := D f x
    let H := D₂ f x
    let T := AdSThird.T f x
    ddg a x u p i j = ddg b y (L u) (L p) (L i) (L j) + dg b y (H u p) (L i) (L j) +
      dg b y (L p) (H u i) (L j) + dg b y (L p) (L i) (H u j) +
      dg b y (L u) (H p i) (L j) + b.g y (T u p i) (L j) + b.g y (H p i) (H u j) +
      dg b y (L u) (L i) (H p j) + b.g y (H u i) (H p j) + b.g y (L i) (T u p j) := by
  have df := along (h.df hx) u
  have dg' := (ContDiffAt.differentiableAt hb (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 df (by simp)
  have ddg' := hb.d₂.hasFDerivAt.comp_hasDerivAt_of_eq 0 df (by simp)
  have d (w : E) := (along (h.d2 hx) u).clm_apply (hasDerivAt_const (0:ℝ) w)
  have hd : ContDiffAt ℝ 2 (D f) x := hf.fderiv_right (by norm_num)
  have h₂ : DifferentiableAt ℝ (D₂ f) x :=
    (hd.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have d' (w : E) : HasDerivAt (fun t => D₂ f (ray x u t) p w) (AdSThird.T f x u p w) 0 := by
    simpa only [map_zero,add_zero] using!
      ((along h₂ u).clm_apply (hasDerivAt_const (0:ℝ) p)).clm_apply (hasDerivAt_const (0:ℝ) w)
  have e₁ := ((ddg'.clm_apply (d p)).clm_apply (d i)).clm_apply (d j)
  have e₂ := (dg'.clm_apply (d' i)).clm_apply (d j)
  have e₃ := (dg'.clm_apply (d i)).clm_apply (d' j)
  have eq : (fun t => dg a (ray x u t) p i j) =ᶠ[𝓝 (0:ℝ)]
      (fun t => let z := ray x u t
        fderiv ℝ (coeff b) (f z) (D f z p) (D f z i) (D f z j) +
        coeff b (f z) (D₂ f z p i) (D f z j) + coeff b (f z) (D f z i) (D₂ f z p j)) := by
    have cf : Tendsto (fun t => f (ray x u t)) (𝓝 0) (𝓝 (f x)) := by
      simpa only [ray_zero] using df.continuousAt.tendsto
    filter_upwards [ray_mem h.dom hx u,cf.eventually (ContDiffAt.eventually hb (by norm_num))]
      with t ht ct
    exact (first h ht ct p i j).trans (by rw [Smooth.first ct]; rfl)
  dsimp only
  rw [hb.second,hb.first,hb.first,hb.first,hb.first,hb.first]
  exact eq.deriv_eq.trans (by
    simpa only [Function.comp_apply,ray_zero,map_zero,add_zero,add_apply,
      app,add_assoc] using! ((e₁.fun_add e₂).fun_add e₃).deriv)

theorem natural (h : AdSGeometry.Isometry a b s f) (hx : x ∈ s)
    (hf : ContDiffAt ℝ 3 f x) (hb : Smooth b (f x))
    (sym : ∀ᶠ z in 𝓝 (f x), ∀ i j, b.g z i j = b.g z j i)
    {R S : Tensor4 E} {Γ Δ : E → E → E}
    (fa : Formula a x R Γ) (fb : Formula b (f x) S Δ) :
    ∀ i j k m, R i j k m = S (D f x i) (D f x j) (D f x k) (D f x m) := by
  obtain ⟨t,sub,op,mem⟩ := mem_nhds_iff.mp sym
  have sb := sym.self_of_nhds
  obtain ⟨ts,ts'⟩ := AdSThird.sym hf
  exact AdSChange.natural (H := fun i j => D₂ f x i j) (T := AdSThird.T f x)
    fa fb sb (fun _ => nondegenerate (h.tgt x hx) sb) (h.bij x hx).2 (h.met x hx)
    (h.symm hx) ts ts' (sym_d op mem (fun _ hz => sub hz)) (first h hx hb) (second h hx hb hf)

#print axioms second
#print axioms natural
end PC3461.AdSJet
end
