import AdSPull
import AdSBoost
import AdSWeight
import AdSRiemann

/- Local spacetime rigidity from the metric alone, in normalized AdS
orbit coordinates. No curvature or orbit-preservation hypothesis. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace PC3461.AdSLocal
open AdSGeometry LensBoost AdSNormal AdSJet
set_option synthInstance.maxHeartbeats 500000
attribute [local instance] iF iF' iG iG'

structure Patch (a : Chart) (x : E) : Prop where
  smooth : Smooth a x
  near : ∀ᶠ y in 𝓝 x, Regular a y ∧ ∀ u w, a.g y u w = a.g y w u

variable {a b : Chart} {x : E} {R : Tensor4 E} {Γ : E → E → E}

theorem Patch.curvature (h : Patch a x) :
    ∃ (R : Tensor4 E) (Γ : E → E → E), Formula a x R Γ ∧ Curvature R := by
  obtain ⟨s,sub,op,hx⟩ := mem_nhds_iff.mp h.near
  have sy : ∀ y ∈ s, ∀ u w, a.g y u w = a.g y w u := fun _ hy => (sub hy).2
  exact AdSRiemann.exists_curvature (sub hx).1 (sy _ hx)
    ⟨_,h.smooth.first⟩ ⟨_,h.smooth.second⟩ (sym_d op hx sy)
    h.smooth.symm (sym_dd op hx sy)

theorem Patch.invariant (h : Patch a x) (hc : a.c = 1) (data : Profile a)
    (rf : Formula a x R Γ) : Preserves R (AdSTwist.boost a x) := by
  have two : (0:ℝ) < 2 := by norm_num
  obtain ⟨s,hs,iso⟩ := AdSBoost.localIso hc two data h.near
  have hx := mem_of_mem_nhds hs
  have fix := AdSBoost.fixed x two
  have hh : Patch a (AdSBoost.lift x 2 x) := fix.symm ▸ h
  have rf' : Formula a (AdSBoost.lift x 2 x) R Γ := fix.symm ▸ rf
  have met := AdSJet.natural iso hx (AdSBoost.smooth x two) hh.smooth
    (hh.near.mono (fun _ t => t.2)) rf rf'
  obtain ⟨up,down,vert⟩ := AdSBoost.differential (x := x) hc two
  obtain ⟨reg,sym⟩ := h.near.self_of_nhds
  exact AdSWeight.preserves ⟨(AdSTwist.null_frame reg sym).2.2,up,down,vert⟩ met

private theorem tensors (a : Chart) : ∃ (R : E → Tensor4 E) (Γ : E → E → E → E),
    ∀ x, Patch a x → Formula a x (R x) (Γ x) ∧ Curvature (R x) := by
  have ex (x : E) : ∃ (R : Tensor4 E) (Γ : E → E → E),
      Patch a x → Formula a x R Γ ∧ Curvature R := by
    by_cases h : Patch a x
    · obtain ⟨R,Γ,u⟩ := h.curvature
      exact ⟨R,Γ,fun _ => u⟩
    exact ⟨0,0,fun hx => (h hx).elim⟩
  choose R Γ p using ex
  exact ⟨R,Γ,p⟩

/-- A C³ metric isometry on connected regular charts preserves leaf
patches. One simultaneous sign on both angles recovers the exact pair. -/
theorem pair {s : Set E} {f : E → E} {G A P ω : ℝ → ℝ} {k : ℝ}
    (iso : AdSGeometry.Isometry a b s f) (conn : IsPreconnected s)
    (d3 : ∀ x ∈ s, ContDiffAt ℝ 3 f x) (ca : a.c = 1) (cb : b.c = 1)
    (pa : ∀ x ∈ s, Patch a x) (pb : ∀ x ∈ s, Patch b (f x))
    (src : AdSTwist.Biaxial a G A P ω) (tgt : Profile b)
    (hk : k ≠ 0) (dp : ∀ x ∈ s, DifferentiableAt ℝ P (X x))
    (tw : ∀ x ∈ s, HasDerivAt ω (k/(G (X x)*P (X x)^2)) (X x)) :
    ∃ σ : ℝ, σ^2 = 1 ∧
    let F := angles σ ∘ f
    (∀ t ⊆ s, IsPreconnected t → (∀ x ∈ t, ∀ y ∈ t, y-x ∈ V) →
      ∀ x ∈ t, ∀ y ∈ t, F y - F x ∈ V) ∧
    ∀ x ∈ s, ∀ u ∈ V, D F x u ∈ V ∧
      (∀ w ∈ V, a.g x u w = b.g (F x) (D F x u) (D F x w)) ∧
      oneForm a x u = oneForm b (F x) (D F x u) := by
  obtain ⟨R,Γ,ra⟩ := tensors a
  obtain ⟨S,Δ,rb⟩ := tensors b
  have sa : ∀ x ∈ s, ∀ u w, a.g x u w = a.g x w u :=
    fun x hx => (pa x hx).near.self_of_nhds.2
  have data : Profile a := ⟨G,A,P,ω,src.warp,src.vertical⟩
  refine AdSTwist.pair iso conn src tgt sa hk dp tw R S
    (fun x hx => (ra x (pa x hx)).2) ?_ ?_ ?_ ?_
  · exact fun x hx => AdSJet.natural iso hx (d3 x hx) (pb x hx).smooth
      ((pb x hx).near.mono (fun _ t => t.2))
      (ra x (pa x hx)).1 (rb (f x) (pb x hx)).1
  · exact fun x hx => (pa x hx).invariant ca data (ra x (pa x hx)).1
  · exact fun x hx => (pb x hx).invariant cb tgt (rb _ (pb x hx)).1
  · exact fun x hx => normal iso.dom hx iso.src sa data (pa x hx).smooth.d (ra x (pa x hx)).1

#print axioms Patch.curvature
#print axioms Patch.invariant
#print axioms pair
end PC3461.AdSLocal
end
