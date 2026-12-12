import Comparison

/- Two simply connected open patches with path-connected intersection.
Path classes glue by propagating the class of a path from one fixed
base point. No triangulation of the input loop is needed. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace PC3461.Spherical

open Path.Homotopic.Quotient

variable {X : Type*} [TopologicalSpace X] {A B : Set X} {x y z : X}

theorem paths (h : IsSimplyConnected A) (p q : Path x y)
    (hp : ∀ t, p t ∈ A) (hq : ∀ t, q t ∈ A) : mk p = mk q := by
  have hx : x ∈ A := by simpa using hp 0
  have hy : y ∈ A := by simpa using hp 1
  let P : Path (⟨x,hx⟩ : A) (⟨y,hy⟩ : A) :=
    ⟨⟨fun t => ⟨p t,hp t⟩,p.continuous.subtype_mk hp⟩,by ext; simp,by ext; simp⟩
  let Q : Path (⟨x,hx⟩ : A) (⟨y,hy⟩ : A) :=
    ⟨⟨fun t => ⟨q t,hq t⟩,q.continuous.subtype_mk hq⟩,by ext; simp,by ext; simp⟩
  have e := (simply_connected_iff_paths_homotopic'.mp h).2 P Q
  exact Path.Homotopic.Quotient.eq.mpr (e.map ⟨Subtype.val,continuous_subtype_val⟩)

def Follow (σ : ∀ w : X, Path z w) (γ : Path x y) (s t : unitInterval) : Prop :=
  (mk (σ (γ s))).trans (mk (γ.subpath s t)) = mk (σ (γ t))

variable {σ : ∀ w : X, Path z w} {γ : Path x y} {s t u : unitInterval}

theorem compose (h : Follow σ γ s t) (k : Follow σ γ t u) : Follow σ γ s u := by
  unfold Follow at *
  rw [← Path.Homotopic.mk_subpath_trans_mk_subpath γ s t u,← trans_assoc,h,k]

theorem follow (h : IsSimplyConnected A) (e : ∀ w ∈ A, ∀ l, σ w l ∈ A)
    (sub : uIcc s t ⊆ γ ⁻¹' A) : Follow σ γ s t := by
  unfold Follow
  rw [← mk_trans]
  apply paths h _ _ _ (e _ (sub right_mem_uIcc))
  have inside : range (γ.subpath s t) ⊆ A := by
    rw [Path.range_subpath]
    exact image_subset_iff.mpr sub
  have first : range (σ (γ s)) ⊆ A := range_subset_iff.mpr (e _ (sub left_mem_uIcc))
  rw [← range_subset_iff,Path.trans_range]
  exact union_subset first inside

theorem near (ha : IsOpen A) (h : IsSimplyConnected A) (e : ∀ w ∈ A, ∀ l, σ w l ∈ A)
    (hit : γ s ∈ A) : ∀ᶠ t in 𝓝 s, Follow σ γ s t ∧ Follow σ γ t s := by
  filter_upwards [ordConnectedComponent_mem_nhds.mpr
    ((ha.preimage γ.continuous).mem_nhds (show s ∈ γ ⁻¹' A from hit))] with t ht
  have sub := mem_ordConnectedComponent.mp ht
  exact ⟨follow h e sub,follow h e (by rwa [uIcc_comm])⟩

theorem endpoints (h : Follow σ γ 0 1) :
    (mk (σ x)).trans (mk γ) = mk (σ y) := by
  have aux {d f : X} (hd : d=x) (hf : f=y)
      (e : (mk (σ d)).trans (mk (γ.cast hd hf)) = mk (σ f)) :
      (mk (σ x)).trans (mk γ) = mk (σ y) := by
    subst d f
    exact e
  unfold Follow at h
  rw [Path.subpath_zero_one] at h
  exact aux γ.source γ.target h

theorem two_patches (oa : IsOpen A) (ob : IsOpen B) (ha : IsSimplyConnected A)
    (hb : IsSimplyConnected B) (hc : IsPathConnected (A ∩ B)) (cover : ∀ x, x ∈ A ∨ x ∈ B) :
    SimplyConnectedSpace X := by
  obtain ⟨z,hz⟩ := hc.nonempty
  have ex (w : X) : ∃ p : Path z w, (w ∈ A → ∀ t, p t ∈ A) ∧ (w ∈ B → ∀ t, p t ∈ B) := by
    by_cases a : w ∈ A
    · by_cases b : w ∈ B
      · obtain ⟨p,h⟩ := hc.joinedIn z hz w ⟨a,b⟩
        exact ⟨p,fun _ t => (h t).1,fun _ t => (h t).2⟩
      obtain ⟨p,h⟩ := ha.isPathConnected.joinedIn z hz.1 w a
      exact ⟨p,fun _ => h,fun h' => (b h').elim⟩
    obtain ⟨p,h⟩ := hb.isPathConnected.joinedIn z hz.2 w ((cover w).resolve_left a)
    exact ⟨p,fun h' => (a h').elim,fun _ => h⟩
  choose σ es using ex
  have unique {x y : X} (p : Path x y) :
      (mk (σ x)).trans (mk p) = mk (σ y) := by
    have e (s : unitInterval) : ∀ᶠ t in 𝓝 s, Follow σ p s t ∧ Follow σ p t s :=
      (cover (p s)).elim
        (near oa ha (fun w => (es w).1)) (near ob hb (fun w => (es w).2))
    exact endpoints (PreconnectedSpace.induction₂' (Follow σ p) e
      ⟨fun _ _ _ h k => compose h k⟩ 0 1)
  refine simply_connected_iff_paths_homotopic'.mpr
    ⟨⟨⟨z⟩,fun x y => ⟨(σ x).symm.trans (σ y)⟩⟩,?_⟩
  intro x y p q
  have e := congrArg ((mk (σ x)).symm.trans) ((unique p).trans (unique q).symm)
  rw [← trans_assoc,← trans_assoc,symm_trans,refl_trans,refl_trans] at e
  exact Path.Homotopic.Quotient.eq.mp e

#print axioms paths
#print axioms two_patches
end PC3461.Spherical
end
