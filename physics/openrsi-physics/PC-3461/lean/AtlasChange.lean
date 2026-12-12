import AtlasCover
import LiftData

/- Smoothness across all circles, in arbitrary local representatives.
A unique local choice of a deck translate suffices; no global choice
of angular coordinates is assumed. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace PC3461.Atlas
open Global AdSGeometry LensTorus

variable {m n : ℕ} [NeZero m] [NeZero n] {q : (ZMod m)ˣ} {w : (ZMod n)ˣ}
    {s ψ t χ : ℝ} {x : E} {f : E → E} {φ : Spacetime q → Spacetime w}

def Represents (q : (ZMod m)ˣ) (w : (ZMod n)ˣ) (φ : Spacetime q → Spacetime w)
    (s ψ t χ : ℝ) (f : E → E) (x : E) : Prop :=
  ∀ᶠ y in 𝓝 x, project w t χ (f y) = φ (project q s ψ y)

theorem through {H : E → S3} {L : E → ℂ × ℂ} (h : f x ∈ dom) (cf : ContinuousAt f x)
    (sm : ContDiffAt ℝ ∞ L x) (e : ∀ᶠ y in 𝓝 x, (H y).val = L y)
    (rep : ∀ᶠ y in 𝓝 x, orbit w (H y) = orbit w (sphere t χ (f y))) :
    ContDiffAt ℝ ∞ (fun y => sector (f y)) x := by
  obtain ⟨θ,hθ,eq⟩ := (orbit_eq w _ _).mp rep.self_of_nhds
  let A := fun y => rotateS θ (H y)
  have c : ContinuousAt H x := Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
    (sm.continuousAt.congr_of_eventuallyEq e)
  have ca : ContinuousAt A x := (continuous_const_vadd θ).continuousAt.comp c
  obtain ⟨o,ho,p⟩ := (covering w).isLocalHomeomorph (sphere t χ (f x))
  have nz : A x ∈ o.source := by unfold A; rwa [eq]
  have loc : ∀ᶠ y in 𝓝 x, A y = sphere t χ (f y) := by
    filter_upwards [ca.eventually (o.open_source.eventually_mem nz),
      ((sphere_cont t χ h).comp cf).eventually (o.open_source.eventually_mem ho),rep]
      with y hy hz he
    apply o.injOn hy hz
    rw [← p]
    exact ((orbit_eq w _ _).mpr ⟨θ,hθ,rfl⟩).symm.trans he
  have ct : rotate θ (L x) = (sphere t χ (f x)).val := by
    rw [← e.self_of_nhds]
    exact congrArg Subtype.val eq
  have cu : ContDiffAt ℝ ∞ (Disk.unpack t χ) (rotate θ (L x)) := by
    rw [ct]
    exact Disk.smooth_unpack ((Disk.chart t χ).map_source h)
  have rot : ContDiff ℝ ∞ (rotate θ) := by unfold rotate; fun_prop
  apply (cu.comp x (rot.contDiffAt.comp x sm)).congr_of_eventuallyEq
  filter_upwards [loc,e,cf.eventually (opened.eventually_mem h)] with y hy he hz
  have l : rotate θ (L y) = (sphere t χ (f y)).val := by
    rw [← he]
    exact congrArg Subtype.val hy
  rw [Function.comp_apply,Function.comp_apply,l]
  exact ((Disk.chart t χ).left_inv hz).symm

theorem Represents.smooth (lift : SmoothLift (q := q) (w := w) φ) (hx : x ∈ dom)
    (hf : f x ∈ dom) (cf : ContinuousAt f x) (rep : Represents q w φ s ψ t χ f x) :
    ContDiffAt ℝ ∞ f x := by
  obtain ⟨c,d,F,L,sm,e,act⟩ := lift
  have h : ∀ᶠ y in 𝓝 x, project w t χ (f y) =
      (c*v y+d,r y/c,orbit w (F (sphere s ψ y))) :=
    rep.mono (fun y hy => hy.trans (act _ _ _))
  have ca : ContDiffAt ℝ ∞ (fun y => sector (f y)) x := by
    apply through (w := w) (t := t) (χ := χ) (H := F ∘ sphere s ψ) hf cf
      (sm.contDiffAt.comp x ((Disk.smooth_build s ψ hx.1).comp x sector_smooth.contDiffAt)) _
      (h.mono (fun y hy => congrArg (fun z => z.2.2) hy.symm))
    filter_upwards [opened.eventually_mem hx] with y hy
    simp only [Function.comp_apply,← e,sphere,Disk.embed_val s ψ hy.1.le]
  have ct : ContDiffAt ℝ ∞ (fun y => v (f y)) x := by
    apply (show ContDiffAt ℝ ∞ (fun y => c*v y+d) x by fun_prop).congr_of_eventuallyEq
    exact h.mono (fun _ hy => congrArg Prod.fst hy)
  have cr : ContDiffAt ℝ ∞ (fun y => r (f y)) x := by
    apply (show ContDiffAt ℝ ∞ (fun y => r y/c) x by fun_prop).congr_of_eventuallyEq
    exact h.mono (fun _ hy => congrArg (fun z => z.2.1) hy)
  have cs : ContDiff ℝ ∞ split := by unfold split; fun_prop
  exact cs.contDiffAt.comp x (ct.prodMk (cr.prodMk ca))

#print axioms through
#print axioms Represents.smooth
end PC3461.Atlas
end
