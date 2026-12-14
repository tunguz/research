import ThreePeak

/- Connectivity consequences for the *upper* part of order three.
An arbitrary subset of the lowest level may be removed. This includes
deleting the unique homogeneous resonance at the seed level. -/
open Set Metric
set_option autoImplicit false
noncomputable section
namespace PC3461.Projection.Three

variable {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace Ω]

def upper (K : Ω → ℝ) (U : Set Ω) (q : ℝ) := {p | p ∈ U ∧ q ≤ K p}

def parameters (K : Ω → ℝ) (realize : E → Ω) (S : Set E) (U : Set Ω) (q : ℝ) :=
  {x | x ∈ disk S ∧ realize x ∈ upper K U q}

namespace Surface
variable {K : Ω → ℝ} {realize : E → Ω} {S : Set E} {Γ P : E → ℂ}
    {peak p p₀ : Ω} {x y : E} {U : Set Ω} {q : ℝ}
    (H : Surface K realize S Γ P)
include H

/-- Every open chord between distinct high parameters rises strictly
above the lower level, including chords between two boundary points. -/
theorem chordAbove (hx : x ∈ disk S) (hy : y ∈ disk S) (hne : x ≠ y)
    (h₀ : cutoff ≤ q) (hxq : q ≤ K (realize x)) (hyq : q ≤ K (realize y)) :
    ∀ z ∈ openSegment ℝ x y, q < K (realize z) := by
  rintro _ ⟨a,b,ha,hb,hab,rfl⟩
  have hc := H.concavity.2 hx hy hne ha hb hab
  dsimp only at hc
  rw [H.identity x hx,H.identity y hy,
    H.identity _ (H.disk_convex hx hy ha.le hb.le hab),smul_eq_mul,smul_eq_mul] at hc
  have hq : q ∈ Ioi (0:ℝ) := cutoff_lt.1.trans_le h₀
  have hs := mul_le_mul_of_nonneg_left
    (logValue_strict.monotoneOn hq (H.positive _) hxq) ha.le
  have ht := mul_le_mul_of_nonneg_left
    (logValue_strict.monotoneOn hq (H.positive _) hyq) hb.le
  apply (logValue_strict.lt_iff_lt hq (H.positive _)).mp
  linarith only [hs,ht,hc,congrArg (fun v => v*logValue q) hab]

theorem convexParams (h₀ : cutoff ≤ q) (keep : ∀ p, q < K p → p ∈ U) :
    Convex ℝ (parameters K realize S U q) := by
  apply convex_iff_openSegment_subset.mpr
  intro x hx y hy
  by_cases hxy : x = y
  · subst y
    simpa using hx
  intro z hz
  have hq := H.chordAbove hx.1 hy.1 hxy h₀ hx.2.2 hy.2.2 z hz
  exact ⟨H.disk_convex.openSegment_subset hx.1 hy.1 hz,keep _ hq,hq.le⟩

theorem upperImage (h₀ : cutoff ≤ q) :
    realize '' parameters K realize S U q = upper K U q := by
  ext p
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact hx.2
  · intro hp
    obtain ⟨x,hx,he⟩ := H.represent (h₀.trans hp.2)
    exact ⟨x,⟨hx,he.symm ▸ hp⟩,he⟩

theorem pathConnected (h₀ : cutoff ≤ q) (keep : ∀ p, q < K p → p ∈ U)
    (hp : p ∈ upper K U q) : IsPathConnected (upper K U q) := by
  rw [← H.upperImage h₀] at hp ⊢
  obtain ⟨x,hx,_⟩ := hp
  exact ((H.convexParams h₀ keep).isPathConnected ⟨x,hx⟩).image'
    (H.cont.mono fun _ h => h.1)

theorem completed (hp : q ≤ K peak) (h₀ : cutoff ≤ q) :
    IsPathConnected {p | q ≤ K p} := by
  simpa [upper] using H.pathConnected h₀ (U := univ) (fun _ _ => trivial)
    (p := peak) ⟨trivial,hp⟩

/-- For q = K₃ take p₀ to be the homogeneous resonance. Every retained
profile above or at q lies in a path component whose closure contains p₀. -/
theorem attached (h₀ : cutoff ≤ q) (keep : ∀ p, q < K p → p ∈ U)
    (hp : p ∈ upper K U q) (ht : q < K peak) (ha : K p₀ = q) :
    p₀ ∈ closure (pathComponentIn U p) := by
  obtain ⟨x,hx,hex⟩ := H.represent (p := p₀) (h₀.trans ha.ge)
  obtain ⟨y,hy,hey⟩ := H.represent (h₀.trans ht.le)
  have hne : x ≠ y := by
    rintro rfl
    rw [← hey,hex,ha] at ht
    exact lt_irrefl _ ht
  have hq := H.chordAbove hx hy hne h₀ (by rw [hex,ha]) (by rw [hey]; exact ht.le)
  have hcont := (H.cont x hx).mono (H.disk_convex.openSegment_subset hx hy)
  have hc : x ∈ closure (openSegment ℝ x y) := by
    rw [closure_openSegment]
    exact left_mem_segment _ _ _
  rw [← hex]
  apply hcont.mem_closure hc
  intro z hz
  have hzq := hq z hz
  exact ((H.pathConnected h₀ keep hp).joinedIn _ hp _
    ⟨keep _ hzq,hzq.le⟩).mono fun _ h => h.1

/-- With one retained profile at the lower endpoint, no intermediate
angular value in the cap can be missing. -/
theorem upperRange (h₀ : cutoff ≤ q) (keep : ∀ p, q < K p → p ∈ U)
    (ht : q < K peak) (hm : IsLocalMax K peak)
    (ha : K p₀ = q) (hu : p₀ ∈ U) (hK : Continuous K) :
    K '' upper K U q = Icc q (K peak) := by
  have hp : peak ∈ upper K U q := ⟨keep _ ht,ht.le⟩
  apply Subset.antisymm
  · rintro _ ⟨z,hz,rfl⟩
    refine ⟨hz.2,?_⟩
    by_cases hn : z = peak
    · exact le_of_eq (congrArg K hn)
    · exact (H.globalPeak (h₀.trans ht.le) hm hn).le
  · have hpc := (H.pathConnected h₀ keep hp).isConnected.isPreconnected
    have h := hpc.intermediate_value (a := p₀) ⟨hu,ha.ge⟩ hp hK.continuousOn
    rwa [ha] at h

theorem angularRange (keep : ∀ p, seed < K p → p ∈ U)
    (ht : seed < K peak) (hm : IsLocalMax K peak)
    (continuation : Ioc 0 seed ⊆ K '' U) (hK : Continuous K) :
    K '' U = Ioc 0 (K peak) := by
  obtain ⟨a,ha,he⟩ := continuation (show seed ∈ Ioc 0 seed from ⟨seed_pos,le_rfl⟩)
  have hm' := H.upperRange cutoff_lt.2.le keep ht hm he ha hK
  apply Subset.antisymm
  · rintro _ ⟨z,hz,rfl⟩
    refine ⟨H.positive z,?_⟩
    rcases le_total (K z) seed with hs|hs
    · exact hs.trans ht.le
    · exact (show K z ∈ Icc seed (K peak) by rw [← hm']; exact ⟨z,⟨hz,hs⟩,rfl⟩).2
  · intro k hk
    rcases le_total k seed with hs|hs
    · exact continuation ⟨hk.1,hs⟩
    · have hi : k ∈ K '' upper K U seed := hm'.symm ▸ (show k ∈ Icc seed (K peak) from ⟨hs,hk.2⟩)
      exact image_mono (show upper K U seed ⊆ U from fun _ h => h.1) hi

#print axioms chordAbove
#print axioms convexParams
#print axioms upperImage
#print axioms pathConnected
#print axioms completed
#print axioms attached
#print axioms upperRange
#print axioms angularRange
end Surface
end PC3461.Projection.Three
end
