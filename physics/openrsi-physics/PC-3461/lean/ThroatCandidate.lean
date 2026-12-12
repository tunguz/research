import ThroatLocal

/- Continue along the regular part of a proposed spherical motion.
This locus is connected even though the actual local isometry was
not assumed to preserve either axis. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace PC3461.Throat
open Global AdSGeometry Cone

variable {n : ℕ} [NeZero n] {w : (ZMod n)ˣ} {a b : Space} {x : E}
  {j : ℝ} {U : Endo}

def motion (U : Endo) (h : Unitary U j) : S3 ≃ₜ S3 := by
  have : CompactSpace S3 := by
    have c := isCompact_range Orbit.cover_cont
    rw [Orbit.cover_surj.range_eq] at c
    exact ⟨c⟩
  exact Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (Cone.action U h) (action_bijective U h)) (action_cont U h)

def trial (a : Space) (w : (ZMod n)ˣ) (U : Endo) (h : Unitary U j) (x : E) : Spacetime w :=
  (v x,r x,descend w U h (ang a x))

theorem chart (ha : Twisted a) (w : (ZMod n)ˣ) (U : Endo) (h : Unitary U j) :
    IsLocalHomeomorphOn (trial a w U h) band := by
  intro x hx
  obtain ⟨e1,h1,eq1⟩ := AddCircle.isLocalHomeomorph_coe (1:ℝ) (phase a x).1
  obtain ⟨e2,h2,eq2⟩ := AddCircle.isLocalHomeomorph_coe (1:ℝ) (phase a x).2
  obtain ⟨e3,h3,eq3⟩ := (covering w).isLocalHomeomorph (Cone.action U h (ang a x))
  let D := (Homeomorph.refl ℝ).toOpenPartialHomeomorph
  let convert := D.prod (e1.prod e2)
  let polarQ := polar.trans ((motion U h).toOpenPartialHomeomorph.trans e3)
  let hor := D.prod (D.prod (convert.trans polarQ))
  let F := (rodHomeo ha).toOpenPartialHomeomorph.trans hor
  have eq (z : E) : convert (X z,phase a z) = (X z,LensLattice.reduce (phase a z)) := by
    change (X z,e1 _, e2 _) = _
    rw [← eq1,← eq2]
    rfl
  refine ⟨F,?_,?_⟩
  · refine ⟨trivial,trivial,trivial,⟨trivial,h1,h2⟩,?_⟩
    change convert (X x,phase a x) ∈ polarQ.source
    rw [eq]
    exact ⟨hx,trivial,h3⟩
  funext z
  change (v z,r z,orbit w (Cone.action U h (ang a z))) =
    (v z,r z,e3 (Cone.action U h (polar (convert (X z,phase a z)))))
  rw [eq,← eq3]
  rfl

def Good (a b : Space) (w : (ZMod n)ˣ) (U : Endo) (h : Unitary U j) :=
  {x ∈ band | trial a w U h x ∈ projection b w '' band}

theorem regular_iff (b : Space) (hb : Twisted b) (w : (ZMod n)ˣ)
    (z : Horizon w) (V R V' R' : ℝ) :
    (V,R,z) ∈ projection b w '' band ↔ (V',R',z) ∈ projection b w '' band := by
  rw [(ambient hb w).axes,(ambient hb w).axes]
  rfl

theorem regular_connected (ha : Twisted a) (hb : Twisted b) (w : (ZMod n)ˣ)
    (h : Unitary U j) :
    IsConnected (Good a b w U h) ∧ band ⊆ closure (Good a b w U h) := by
  apply Cone.inherit band_connected (fun _ hx => hx.1)
  intro x hx
  by_cases hit : trial a w U h x ∈ projection b w '' band
  · have o : IsOpen (Good a b w U h) := ((chart ha w U h).continuousOn).isOpen_inter_preimage
      band_open (ambient hb w).isOpen
    intro W hW
    obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp
      (inter_mem hW (o.mem_nhds (show x ∈ Good a b w U h from ⟨hx,hit⟩)))
    refine ⟨Metric.ball x r,Metric.ball_mem_nhds x hr,fun _ hi => (sub hi).1,?_⟩
    rw [inter_eq_self_of_subset_left (fun _ hi => (sub hi).2)]
    exact Metric.isConnected_ball hr
  obtain ⟨F,hF,e⟩ := chart ha w U h x hx
  have d : Through (projection b w '' band) (F x) := by
    rw [← e]
    exact axis_through hb w _ hit
  rw [← F.left_inv hF]
  apply Cone.transfer F.symm (F.map_source hF) d
  have c : ContinuousAt F.symm (F x) := F.symm.continuousAt (F.map_source hF)
  filter_upwards [F.open_target.eventually_mem (F.map_source hF),
    c.eventually (band_open.eventually_mem (show F.symm (F x) ∈ band by rw [F.left_inv hF]; exact hx))]
    with z hz h'
  change _ ↔ F.symm z ∈ band ∧ trial _ _ _ _ (F.symm z) ∈ _
  rw [e,F.right_inv hz,and_iff_right h']

#print axioms chart
#print axioms regular_iff
#print axioms regular_connected
end PC3461.Throat
end
