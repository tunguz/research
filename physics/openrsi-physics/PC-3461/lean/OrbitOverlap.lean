import OrbitCoordinates

/- The regular-overlap test is invariant under normalization. The
same homeomorphism is used on both sides, expressed in different
coordinates. No lift or differential invertibility is assumed. -/
open Set Filter Topology BiaxialHorizon
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
namespace PC3461.Orbit.Resolution
open LensTorus Global AdSGeometry

variable {H : Type*} [TopologicalSpace H] [AddAction Torus H]
  {K : Type*} [TopologicalSpace K] [AddAction Torus K]
  {Λ : ℝ} {s : Adapted H} {t : Adapted K} (A : Resolution s Λ) (B : Resolution t Λ)
  {φ : (ℝ × ℝ × H) ≃ₜ (ℝ × ℝ × K)}

theorem forward (h : s.Preserves t A.p.c B.p.c φ) :
    Global.Preserves A.p.space B.p.space A.q B.q (A.conjugate B φ) := by
  intro x hx f cf hf rep
  let g := B.p.undo ∘ f ∘ A.p.change
  have cg : ContinuousAt g (A.p.undo x) := by
    have c : ContinuousAt f (A.p.change (A.p.undo x)) := by rwa [A.p.right_inverse]
    exact B.p.smooth_pair.2.continuous.continuousAt.comp
      (c.comp A.p.smooth_pair.1.continuous.continuousAt)
  have hs : A.p.undo x ∈ s.openChart := original_mem A.p hx
  have ht : g (A.p.undo x) ∈ t.openChart := by
    simpa only [g,Function.comp_apply,A.p.right_inverse] using
      (show B.p.undo (f x) ∈ t.openChart from original_mem B.p hf)
  have e : ∀ᶠ z in 𝓝 (A.p.undo x), t.project (g z) = φ (s.project z) := by
    have r : ∀ᶠ z in 𝓝 (A.p.change (A.p.undo x)),
        projection B.p.space B.q (f z) = A.conjugate B φ (projection A.p.space A.q z) := by
      rwa [A.p.right_inverse]
    filter_upwards [A.p.smooth_pair.1.continuous.continuousAt.eventually r,
      s.isOpen.eventually_mem hs,cg.eventually (t.isOpen.eventually_mem ht)] with z hz hz₁ hz₂
    apply B.homeo.injective
    rw [B.original hz₂]
    change projection B.p.space B.q (B.p.change (B.p.undo (f (A.p.change z)))) = _
    rw [B.p.right_inverse,hz,← A.original hz₁]
    change B.homeo (φ (A.homeo.symm (A.homeo (s.project z)))) = _
    rw [A.homeo.symm_apply_apply]
  obtain ⟨sm,met⟩ := h _ hs g cg ht e
  have k := raw_pull A.p B.p hx hf ⟨sm,fun u w => by rw [one_mul]; exact (met u w).symm⟩
  exact ⟨k.1,fun u w => by simpa only [one_mul,field] using (k.2 u w).symm⟩

theorem backward (h : Global.Preserves A.p.space B.p.space A.q B.q (A.conjugate B φ)) :
    s.Preserves t A.p.c B.p.c φ := by
  intro x hx f cf hf rep
  let g := B.p.change ∘ f ∘ A.p.undo
  have cg : ContinuousAt g (A.p.change x) := by
    have c : ContinuousAt f (A.p.undo (A.p.change x)) := by rwa [A.p.left_inverse]
    exact B.p.smooth_pair.1.continuous.continuousAt.comp
      (c.comp A.p.smooth_pair.2.continuous.continuousAt)
  have hs : A.p.change x ∈ band := (A.p.maps _).mpr hx
  have ht : g (A.p.change x) ∈ band := by
    simpa only [g,Function.comp_apply,A.p.left_inverse] using (B.p.maps _).mpr hf
  have e : ∀ᶠ z in 𝓝 (A.p.change x), projection B.p.space B.q (g z) =
      A.conjugate B φ (projection A.p.space A.q z) := by
    have r : ∀ᶠ z in 𝓝 (A.p.undo (A.p.change x)), t.project (f z) = φ (s.project z) := by
      rwa [A.p.left_inverse]
    have tgt : ∀ᶠ z in 𝓝 (A.p.undo (A.p.change x)), f z ∈ t.openChart := by
      rw [A.p.left_inverse]
      exact cf.eventually (t.isOpen.eventually_mem hf)
    filter_upwards [A.p.smooth_pair.2.continuous.continuousAt.eventually (r.and tgt),
      band_open.eventually_mem hs] with z hz hz₁
    change projection B.p.space B.q (B.p.change (f (A.p.undo z))) =
      B.homeo (φ (A.homeo.symm (projection A.p.space A.q z)))
    rw [← B.original hz.2,hz.1,A.normalized hz₁]
  obtain ⟨sm,met⟩ := h _ hs g cg ht e
  have k := normal_pull A.p B.p (x := x) (f := f) hx hf
    ⟨sm,fun u w => by rw [one_mul]; exact (met u w).symm⟩
  exact ⟨k.1,fun u w => by simpa only [one_mul] using (k.2 u w).symm⟩

theorem overlap_iff :
    s.Preserves t A.p.c B.p.c φ ↔
    Overlap A.p.space B.p.space (projection A.p.space A.q)
      (projection B.p.space B.q) (A.conjugate B φ) :=
  ⟨fun h => (A.forward B h).overlap A.p.full B.p.full A.p.twisted B.p.twisted,
    fun h => A.backward B (h.preserves B.p.full B.p.twisted)⟩

#print axioms forward
#print axioms backward
#print axioms overlap_iff
end PC3461.Orbit.Resolution
end
