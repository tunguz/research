import GlobalProjection

/- Each fixed-base slice closes up to the entire lens quotient, not
just a torus patch. All ambient topological inputs are verified. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace PC3461.Global
open AdSGeometry
variable {a b : Space} {n m : ℕ} [NeZero n] [NeZero m]

def leaf (q : (ZMod n)ˣ) (V R : ℝ) : Set (Spacetime q) :=
  {y | y.1 = V ∧ y.2.1 = R}

theorem filled (ha : Twisted a) (q : (ZMod n)ˣ) (x : E) :
    closure (projection a q '' slice x) = leaf q (v x) (r x) := by
  have closed : IsClosed (leaf q (v x) (r x)) :=
    (isClosed_eq continuous_fst continuous_const).inter
      (isClosed_eq (continuous_fst.comp continuous_snd) continuous_const)
  apply Subset.antisymm
  · apply closure_minimal _ closed
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨hv,hr⟩ := memV.mp hz.2
    rw [map_sub,sub_eq_zero] at hv hr
    exact ⟨hv,hr⟩
  rintro ⟨V,R,p⟩ ⟨hv,hr⟩
  change V = v x at hv
  change R = r x at hr
  subst V R
  obtain ⟨z,rfl⟩ := orbit_surj q p
  obtain ⟨w,hw⟩ := point_surj z
  let F := fun t => (v x,r x,orbit q (point t w))
  have hc : ContinuousOn F I :=
    continuousOn_const.prodMk (continuousOn_const.prodMk
      ((orbit_cont q).comp_continuousOn (point_cont w)))
  have map : MapsTo F J (projection a q '' slice x) := by
    intro t ht
    refine ⟨pack a (v x) (r x) t w,⟨?_,?_⟩,projection_pack ha q _ _ _ _⟩
    · change X (pack a _ _ t w) ∈ J
      rwa [pack_X]
    simp [memV]
  have hit := ((hc _ (coord_mem z)).mono Ioo_subset_Icc_self).mem_closure
    (by rw [show closure J = I from closure_Ioo (by norm_num)]; exact coord_mem z) map
  simpa only [F,hw] using hit

theorem ambient (ha : Twisted a) (q : (ZMod n)ˣ) :
    Ambient (projection a q) (radius q) := by
  refine ⟨fun _ hx => congrArg (fun z : ℝ => z^2) (projection_coord a q hx),
    ?_,radius_cont q,?_⟩
  · intro y
    constructor
    · rintro ⟨x,hx,rfl⟩
      have xi : X x ∈ J := hx
      unfold radius
      rw [projection_coord a q hx]
      intro h
      exact (sq_eq_one_iff.mp h).elim xi.2.ne xi.1.ne'
    rintro h
    obtain ⟨V,R,p⟩ := y
    obtain ⟨z,rfl⟩ := orbit_surj q p
    change coord z ^ 2 ≠ 1 at h
    obtain ⟨w,hw⟩ := point_surj z
    refine ⟨pack a V R (coord z) w,?_,by rw [projection_pack ha,hw]⟩
    change X (pack a _ _ _ w) ∈ J
    rw [pack_X]
    obtain ⟨l,r⟩ := coord_mem z
    exact ⟨l.lt_of_ne (by intro e; rw [← e] at h; norm_num at h),
      r.lt_of_ne (by intro e; rw [e] at h; norm_num at h)⟩
  rintro ⟨V,R,p⟩
  let x : E := (V,R,0,0,0)
  apply closure_mono (image_mono (show slice x ⊆ band from fun _ hz => hz.1))
  rw [filled ha]
  exact ⟨rfl,rfl⟩

variable {v' : (ZMod m)ˣ} {w : (ZMod n)ˣ} {φ : Spacetime v' ≃ₜ Spacetime w}

/-- Necessity on the actual spacetime quotients. No orbit, period,
leaf, sign, angular derivative or topological-density assumptions. -/
theorem necessary (ha : Twisted a) (hb : Twisted b) (vary : Varying a)
    (h : Overlap a b (projection a v') (projection b w) φ) :
    m = n ∧ a.K = b.K ∧
      ∃ u : ℝ, u^2 = 1 ∧ Same u a.G a.P a.Q b.G b.P b.Q ∧
        HEq w (if swap u then v'⁻¹ else v') :=
  globalLabels (ambient ha _) (ambient hb _) (projects ha _) (projects hb _)
    (Disk.twisting ha) (Disk.twisting hb) ha hb vary h

/-- In particular all points on both collapsing circles are included
in the equality of horizon sections. -/
theorem wholeLeaves (ha : Twisted a) (hb : Twisted b) (vary : Varying a)
    (h : Overlap a b (projection a v') (projection b w) φ) (V R : ℝ) :
    ∃ V' R', φ '' leaf v' V R = leaf w V' R' := by
  obtain ⟨j,u,_,_,all⟩ := sections (ambient ha _) (ambient hb _) (projects hb _)
    ha hb vary h
  let x : E := (V,R,0,0,0)
  have hx : x ∈ band := by change (0:ℝ) ∈ J; constructor <;> norm_num
  obtain ⟨y,_,_,_,_,_,eq⟩ := all _ hx
  rw [filled ha,filled hb] at eq
  exact ⟨v y,r y,eq⟩

#print axioms filled
#print axioms ambient
#print axioms necessary
#print axioms wholeLeaves
end PC3461.Global
end
