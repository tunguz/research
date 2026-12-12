import RicciContinuity

/- Change of coordinates from arbitrary C² metrics to a regular orbit patch.
The source has no preferred radial or angular directions. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 500000
noncomputable section
namespace PC3461.Ricci
open AdSGeometry AdSNormal AdSJet LensBoost
attribute [local instance] iF iF' iG iG'
attribute [local instance] i₁ i₁' i₂ i₂'
private abbrev Map₁ := E →L[ℝ] E
private abbrev Map₂ := E →L[ℝ] Map₁
local instance iH : NormedAddCommGroup Map₁ := inferInstance
local instance iH' : NormedSpace ℝ Map₁ := inferInstance
local instance iJ : NormedAddCommGroup Map₂ := inferInstance
local instance iJ' : NormedSpace ℝ Map₂ := inferInstance


structure Pull (a b : Chart) (f : E → E) (x : E) : Prop where
  smooth : ContDiffAt ℝ 3 f x
  bij : Function.Bijective (D f x)
  met : ∀ᶠ y in 𝓝 x, ∀ i j, a.g y i j = b.g (f y) (D f y i) (D f y j)

variable {a b : Chart} {x : E} {f : E → E}

theorem Pull.d2 (h : Pull a b f x) : DifferentiableAt ℝ (D f) x :=
  (h.smooth.fderiv_right (m:=1) (by norm_num)).differentiableAt (by simp)

theorem Pull.near (h : Pull a b f x) : ∀ᶠ y in 𝓝 x, Pull a b f y := by
  let i := ContinuousLinearEquiv.ofBijective (D f x) (LinearMap.ker_eq_bot.mpr h.bij.1)
    (LinearMap.range_eq_top.mpr h.bij.2)
  have e : (D f x).IsInvertible := ⟨i,rfl⟩
  filter_upwards [h.smooth.eventually (by norm_num),h.met.eventually_nhds,
    h.d2.continuousAt.eventually (ContinuousLinearMap.isOpen_setOfPred_isInvertible.eventually_mem e)]
    with y cy hy he
  obtain ⟨j,eq⟩ := he
  exact ⟨cy,by rw [← eq]; exact j.bijective,hy⟩

private theorem tend (u : E) : Tendsto (ray x u) (𝓝 0) (𝓝 x) := by
  simpa using (ray_d x u).continuousAt.tendsto

theorem first (h : Pull a b f x)
    (hb : Smooth b (f x)) (p i j : E) :
    dg a x p i j = dg b (f x) (D f x p) (D f x i) (D f x j) +
      b.g (f x) (D₂ f x p i) (D f x j) + b.g (f x) (D f x i) (D₂ f x p j) := by
  have dg' := (ContDiffAt.differentiableAt hb (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 (along (h.smooth.differentiableAt (by norm_num)) p) (by simp)
  have d (w : E) := (along (h.d2) p).clm_apply (hasDerivAt_const 0 w)
  have e := (dg'.clm_apply (d i)).clm_apply (d j)
  have eq : (fun t => a.g (ray x p t) i j) =ᶠ[𝓝 (0:ℝ)]
      (fun t => coeff b (f (ray x p t)) (D f (ray x p t) i) (D f (ray x p t) j)) := by
    filter_upwards [(tend p).eventually h.met] with t ht
    exact ht i j
  rw [hb.first]
  exact eq.deriv_eq.trans (by
    simpa only [Function.comp_apply,ray_zero,map_zero,add_zero,add_apply,
      app] using e.deriv)

theorem second (h : Pull a b f x)
    (hb : Smooth b (f x)) (u p i j : E) :
    let y := f x
    let L := D f x
    let H := D₂ f x
    let T := AdSThird.T f x
    ddg a x u p i j = ddg b y (L u) (L p) (L i) (L j) + dg b y (H u p) (L i) (L j) +
      dg b y (L p) (H u i) (L j) + dg b y (L p) (L i) (H u j) +
      dg b y (L u) (H p i) (L j) + b.g y (T u p i) (L j) + b.g y (H p i) (H u j) +
      dg b y (L u) (L i) (H p j) + b.g y (H u i) (H p j) + b.g y (L i) (T u p j) := by
  have df := along (h.smooth.differentiableAt (by norm_num)) u
  have dg' := (ContDiffAt.differentiableAt hb (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 df (by simp)
  have ddg' := hb.d₂.hasFDerivAt.comp_hasDerivAt_of_eq 0 df (by simp)
  have d (w : E) := (along (h.d2) u).clm_apply (hasDerivAt_const (0:ℝ) w)
  have hd : ContDiffAt ℝ 2 (D f) x := h.smooth.fderiv_right (by norm_num)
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
    filter_upwards [(tend u).eventually h.near,cf.eventually (ContDiffAt.eventually hb (by norm_num))]
      with t ht ct
    exact (first ht ct p i j).trans (by rw [Smooth.first ct]; rfl)
  dsimp only
  rw [hb.second,hb.first,hb.first,hb.first,hb.first,hb.first]
  exact eq.deriv_eq.trans (by
    simpa only [Function.comp_apply,ray_zero,map_zero,add_zero,add_apply,
      app,add_assoc] using! ((e₁.fun_add e₂).fun_add e₃).deriv)

theorem Pull.einstein (h : Pull a b f x)
    (sx : Smooth a x) (nx : Nonsingular a x) (p : AdSLocal.Patch b (f x))
    (e : Einstein b (f x)) : Einstein a x := by
  obtain ⟨s,sub,op,hx⟩ := mem_nhds_iff.mp p.near
  obtain ⟨reg,sym⟩ := p.near.self_of_nhds
  obtain ⟨t,t'⟩ := AdSThird.sym h.smooth
  have nd := fun u => nondegenerate (u:=u) reg sym
  have nb := nonsingular nd
  have val := h.met.self_of_nhds
  exact pull h.bij val (AdSChange.natural (H:=fun i j => D₂ f x i j) (T:=AdSThird.T f x)
    (formula sx nx) (formula p.smooth nb) sym nd h.bij.2 val
    (h.smooth.isSymmSndFDerivAt (by norm_num)) t t'
    (sym_d op hx (fun _ hy => (sub hy).2)) (first h p.smooth) (second h p.smooth))
    nx e

#print axioms Pull.einstein
end PC3461.Ricci
end
