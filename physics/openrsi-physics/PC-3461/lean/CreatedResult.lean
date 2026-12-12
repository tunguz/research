import CreatedPull

/- The universal metric comparison for all original charts and all
normalized solid-torus representatives, with arbitrary axis lift. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace PC3461.Created
open Global Original LensTorus AdSGeometry

theorem compare {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {P : Patch X} {Q R : Patch Y} {𝒜 : Set (Patch Y)} {φ : X ≃ₜ Y}
    {x : E} {f g : E → E} {c : ℝ}
    (compat : Carries 𝒜 𝒜 (Homeomorph.refl _) 1) (hq : Q ∈ 𝒜) (hr : R ∈ 𝒜)
    (cf : ContDiffAt ℝ ∞ f x) (hf : f x ∈ Q.dom) (l : Original.Lift P Q φ f x)
    (e : ∀ u, Q.sq (f x) (D f x u)=c*P.sq x u)
    (cg : ContinuousAt g x) (hg : g x ∈ R.dom) (m : Original.Lift P R φ g x) :
    ContDiffAt ℝ ∞ g x ∧ ∀ u, R.sq (g x) (D g x u)=c*P.sq x u := by
  have w : R.proj (g x) = Homeomorph.refl _ (Q.proj (f x)) :=
    m.self_of_nhds.trans l.self_of_nhds.symm
  obtain ⟨k,ck,ek,j⟩ := Original.lift hf hg w
  have lk : Original.Lift P R φ (k ∘ f) x := l.trans j cf.continuousAt
  have eq := Original.same m lk hg ek cg (ck.comp cf.continuousAt)
  obtain ⟨sk,r⟩ := compat Q hq R hr _ hf k ck (ek.symm ▸ hg) j
  refine ⟨(sk.comp x cf).congr_of_eventuallyEq eq,fun u => ?_⟩
  unfold D
  rw [eq.self_of_nhds,eq.fderiv_eq,fderiv_comp x (sk.differentiableAt (by simp))
    (cf.differentiableAt (by simp)),Function.comp_apply,ContinuousLinearMap.comp_apply,r,one_mul,e]

theorem carries {n : ℕ} [NeZero n] {Λ : ℝ} {M : Space} (hl : Λ<0)
    (fa : Full M) (ha : Twisted M) (q : (ZMod n)ˣ) :
    Carries (charts (atlas hl fa ha q) (potential Λ M q)) (disks M q) (homeo hl M q) (-Λ) := by
  rintro _ ⟨p,rfl⟩ R hr x hx g cg hg m
  have h : disk q (center p).s (center p).ψ (filling ha p) ∈ disks M q :=
    ⟨_,_,_,(center p).sign,rfl⟩
  exact compare (atlas_iff.mp (Atlas.consistent fa ha q)) h hr (smooth_into hl fa ha hx)
    (inside_before hl fa ha hx) (represents hl fa ha hx) (pulled hl fa ha hx) cg hg m

#print axioms compare
#print axioms carries
end PC3461.Created
end
