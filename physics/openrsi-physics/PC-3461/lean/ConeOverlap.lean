import ConeConnected

/- The common regular part in the source universal angular chart is
connected and dense, even if the homeomorphism was not required to
send a particular axis anywhere. -/
open Set Filter Topology Metric
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace PC3461.Cone
open Global AdSGeometry

variable {n m : ℕ} [NeZero m] [NeZero n] {a b : Space}
    {q : (ZMod m)ˣ} {w : (ZMod n)ˣ}

private theorem axes_iff {s : ℝ} (hs : s^2=1) (φ : ℝ) {p : Disk.Coord}
    (hp : p ∈ Disk.domain) : p.1 ≠ 0 ↔ coord (Disk.embed s φ p)^2 ≠ 1 := by
  have hx := Disk.maps hs (show Disk.t p.1 ∈ Disk.segment from
    ⟨Disk.tt _,hp.1.le⟩)
  rw [← Disk.point_embed hs _ 0 hp,coord_point hx]
  constructor
  · intro hn e
    have pos : 0 < Disk.t p.1 := by
      by_contra! zero
      unfold Disk.t at zero
      exact hn (Prod.ext (by nlinarith [sq_nonneg p.1.2] : p.1.1=0)
        (by nlinarith [sq_nonneg p.1.1] : p.1.2=0))
    have j := Disk.maps' hs (show Disk.t p.1 ∈ Disk.inside from ⟨pos,hp.1⟩)
    exact (sq_eq_one_iff.mp e).elim j.2.ne j.1.ne'
  · rintro hn he
    apply hn
    simpa [he,Disk.t,Disk.pt] using hs

theorem axis_through (hb : Twisted b) (w : (ZMod n)ˣ) (y : Spacetime w)
    (hy : y ∉ projection b w '' band) : Through (projection b w '' band) y := by
  obtain ⟨U,R,p⟩ := y
  obtain ⟨z,rfl⟩ := orbit_surj w p
  rw [(ambient hb w).axes,not_not] at hy
  change coord z ^ 2=1 at hy
  let s := - coord z
  have hs : s^2=1 := by simpa [s] using hy
  obtain ⟨φ,eq⟩ := Disk.axes hs z (by simp [s])
  obtain ⟨o,oz,oe⟩ := (covering w).isLocalHomeomorph z
  let J := (Homeomorph.refl ℝ).toOpenPartialHomeomorph
  let d := Disk.chart s φ
  let F := J.prod (J.prod (d.trans o))
  have source : ((U,R,0):Box) ∈ F.source := by
    refine ⟨trivial,trivial,?_,?_⟩
    · change (0:Disk.Coord) ∈ Disk.domain
      norm_num [Disk.domain,Disk.t,Real.pi_pos]
    · change Disk.embed s φ 0 ∈ o.source
      rwa [eq]
  have e : F (U,R,0) = (U,R,orbit w z) := by
    change (U,R,o (Disk.embed s φ 0)) = _
    rw [eq,oe]
  rw [← e]
  apply transfer F source (avoids U R)
  filter_upwards [F.open_source.eventually_mem source] with p hp
  rw [(ambient hb w).axes]
  change p.2.2.1 ≠ 0 ↔ radialCoord w (o (Disk.embed s φ p.2.2)) ^ 2 ≠ 1
  rw [← oe]
  exact axes_iff hs φ hp.2.2.1

theorem common_through (ha : Twisted a) (hb : Twisted b)
    (φ : Spacetime q ≃ₜ Spacetime w) {x : E} (hx : x ∈ band) :
    Through (common a b q w φ) x := by
  by_cases h : φ (projection a q x) ∈ projection b w '' band
  · intro U hU
    obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp
      (inter_mem hU ((common_open ha hb φ).mem_nhds (show x ∈ common a b q w φ from ⟨hx,h⟩)))
    refine ⟨ball x r,ball_mem_nhds x hr,fun _ hi => (sub hi).1,?_⟩
    rw [inter_eq_self_of_subset_left (fun _ hi => (sub hi).2)]
    exact isConnected_ball hr
  obtain ⟨i,hi,ei⟩ := localChart ha q x hx
  let F := i.trans φ.toOpenPartialHomeomorph
  have src : x ∈ F.source := ⟨hi,trivial⟩
  have e (x) : F x = φ (projection a q x) := by change φ (i x) = _; rw [ei]
  have d : Through (projection b w '' band) (F x) := by
    rw [e]
    exact axis_through hb w _ h
  rw [← F.left_inv src]
  apply transfer F.symm (F.map_source src) d
  have a : ContinuousAt F.symm (F x) := F.symm.continuousAt (F.map_source src)
  filter_upwards [F.open_target.eventually_mem (F.map_source src),
    a.eventually (band_open.eventually_mem (show F.symm (F x) ∈ band by rw [F.left_inv src]; exact hx))]
    with z hz h'
  change _ ↔ F.symm z ∈ band ∧ φ (projection _ _ (F.symm z)) ∈ _
  rw [← e,F.right_inv hz,and_iff_right h']

end PC3461.Cone
namespace PC3461.Global
open AdSGeometry
variable {n m : ℕ} [NeZero m] [NeZero n] {a b : Space}
    {q : (ZMod m)ˣ} {w : (ZMod n)ˣ}

theorem common_connected (ha : Twisted a) (hb : Twisted b) (φ : Spacetime q ≃ₜ Spacetime w) :
    IsConnected (common a b q w φ) ∧ band ⊆ closure (common a b q w φ) :=
  Cone.inherit band_connected (common_sub _ _ _ _ _) (fun _ => Cone.common_through ha hb φ)

#print axioms common_connected
end PC3461.Global
end
