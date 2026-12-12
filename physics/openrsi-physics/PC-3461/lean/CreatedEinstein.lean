import CreatedResult

/- Full Einstein equation on the original Gaussian null product for
each constructed atlas. No intrinsic vacuum hypothesis is used. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 500000
noncomputable section
namespace PC3461.Created
open Original LensTorus Global AdSGeometry AdSNormal AdSJet LensBoost
attribute [local instance] iF iF' iG iG'
attribute [local instance] Ricci.i₁ Ricci.i₁' Ricci.i₂ Ricci.i₂'

variable {n : ℕ} [NeZero n] {Λ : ℝ} {M : Space} (hl : Λ<0)
    (fa : Full M) (ha : Twisted M) {q : (ZMod n)ˣ} {p : Horizon q} {x : E}
local notation "A" => atlas hl fa ha q
local notation "F" => potential Λ M q
local notation "B" => filling ha p
local notation "ι" => into Λ ha p

theorem component (hx : x ∈ domain A p) (u : E) :
    ContDiffAt ℝ ∞ (fun y => field A F p y u) x := by
  have g : ContDiffAt ℝ ∞ (fun y => (A).g p (rest y) (rest u) (rest u)) x :=
    ((((A).smooth_g p _ hx).comp x rest.contDiff.contDiffAt).clm_apply
      contDiffAt_const).clm_apply contDiffAt_const
  have l : ContDiffAt ℝ ∞ (fun y => (A).h p (rest y) (rest u)) x :=
    (((A).smooth_h p _ hx).comp x rest.contDiff.contDiffAt).clm_apply contDiffAt_const
  have c : ContDiffAt ℝ ∞ (fun y => F ((A).coord p (rest y))) x :=
    (chart_smooth hl fa ha q p hx).comp x rest.contDiff.contDiffAt
  unfold Original.field
  exact ((contDiffAt_const.add g).add ((contDiffAt_const.mul r.contDiff.contDiffAt
    |>.mul contDiffAt_const).mul l)).add
    (((r.contDiff.contDiffAt.pow 2).mul contDiffAt_const).mul c)

theorem signature (hx : x ∈ domain A p) : Atlas.Lorentz (field A F p x) := by
  have ne := neg_ne_zero.mpr hl.ne
  have h := pulled hl fa ha hx
  have u := rank hx F (f:=D ι x) (b:=(B).field (ι x)) ne h
  have y : ι x ∈ Atlas.dom := inside_before hl fa ha hx
  have t := lorentz_scale (((B).signature fa ha (center p).sign y).pull
    (D ι x).toLinearMap u) (inv_pos.mpr (neg_pos.mpr hl))
  have j : (fun z => (-Λ)⁻¹*(B).field (ι x) (D ι x z)) = field A F p x := by
    funext z
    rw [h,inv_mul_cancel_left₀ ne]
  exact j ▸ t

theorem smooth (hx : x ∈ domain A p) : Smooth (Ricci.asChart (field A F p)) x := by
  apply Ricci.smooth_of_components
  intro u w
  have c (z : E) := (component hl fa ha hx z).of_le (show (2:WithTop ℕ∞) ≤ ∞ by simp)
  apply ((((c (u+w)).sub (c u)).sub (c w)).div_const 2).congr_of_eventuallyEq
  filter_upwards [(opened A p).eventually_mem hx] with y hy
  exact Ricci.polarized (g:=field A F p) (signature hl fa ha hy) u w

theorem ricci_pull (hx : x ∈ domain A p) :
    Ricci.Pull (Ricci.asChart (field A F p)) (Ricci.scaled (-Λ)⁻¹ (Ricci.asChart (B).field)) ι x := by
  have ne := neg_ne_zero.mpr hl.ne
  refine ⟨(smooth_into hl fa ha hx).of_le (by simp),
    rank hx F (f:=D ι x) (b:=(B).field (ι x)) ne (pulled hl fa ha hx),?_⟩
  filter_upwards [(opened A p).eventually_mem hx] with y hy
  intro i j
  have u := pulled hl fa ha hy
  have v : ι y ∈ Atlas.dom := inside_before hl fa ha hy
  rw [Ricci.val,Ricci.polarized (signature hl fa ha hy),Ricci.polarized
    ((B).signature fa ha (center p).sign v),← map_add,u,u,u]
  rw [← mul_sub,← mul_sub,mul_div_assoc,inv_mul_cancel_left₀ ne]

theorem einstein (q : (ZMod n)ˣ) :
    let a := atlas hl fa ha q
    let b := potential Λ M q
    ∀ p, ∀ x ∈ Original.domain a p, Atlas.Lorentz (Original.field a b p x) ∧
      Ricci.EinsteinAt Λ (Ricci.asChart (Original.field a b p)) x := by
  intro a b p₀ x₀ hx
  have hf : into Λ ha p₀ x₀ ∈ Atlas.dom := inside_before hl fa ha hx
  have ne := neg_ne_zero.mpr hl.ne
  let d := filling ha p₀
  obtain ⟨_,_,sm,k,e⟩ := Ricci.atlas fa ha (center p₀).sign d hf
  refine ⟨signature hl fa ha hx,?_⟩
  apply (ricci_pull hl fa ha hx).covariance (smooth hl fa ha hx)
    (Ricci.polar_invertible (signature hl fa ha hx)) (Ricci.smooth_scale sm _)
    (k.scale (inv_ne_zero ne)) _ (Ricci.rescale k sm e hl)
  filter_upwards [Atlas.opened.eventually_mem hf] with y hy
  intro i j
  have l := Ricci.polarized (g:=d.field) (d.signature fa ha (center p₀).sign hy)
  rw [Ricci.val,Ricci.val,l,l,add_comm i j]
  ring

#print axioms einstein
end PC3461.Created
end
