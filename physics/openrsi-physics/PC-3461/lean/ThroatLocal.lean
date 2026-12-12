import AtlasResult
import OrbitSphere

/- A local spacetime map need only be defined near one complete
compact angular section. No assumption that it preserves that
section, any axis, or the base orientation is made. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1050000
noncomputable section
namespace PC3461.Throat
open Global AdSGeometry

variable {m n : ℕ} [NeZero m] [NeZero n] {q : (ZMod m)ˣ} {w : (ZMod n)ˣ}
  {a b : Space} {X Y : ℝ} {x : E}

abbrev Map (q : (ZMod m)ˣ) (w : (ZMod n)ˣ) := OpenPartialHomeomorph (Spacetime q) (Spacetime w)

def Complete (φ : Map q w) (X Y : ℝ) : Prop :=
  ∀ y : Horizon q, (X,Y,y) ∈ φ.source

def Meets (a b : Space) (φ : Map q w) (X Y : ℝ) : Prop :=
  ∃ x ∈ band, v x = X ∧ r x = Y ∧ φ (projection a q x) ∈ projection b w '' band

def Preserves (a b : Space) (φ : Map q w) : Prop :=
  ∀ x ∈ band, projection a q x ∈ φ.source →
    ∀ f : E → E, ContinuousAt f x → f x ∈ band →
    (∀ᶠ y in 𝓝 x, projection b w (f y) = φ (projection a q y)) →
    ContDiffAt ℝ 3 f x ∧
    ∀ z t, a.chart.g x z t = b.chart.g (f x) (D f x z) (D f x t)

def Local (a b : Space) (φ : Map q w) : Prop :=
  ∀ x ∈ band, projection a q x ∈ φ.source → φ (projection a q x) ∈ projection b w '' band →
    ∃ s f, x ∈ s ∧ PatchIso a b s f ∧ ∀ z ∈ s, projection b w (f z) = φ (projection a q z)

variable {φ : Map q w}

theorem Preserves.local_lifts (fa : Full a) (fb : Full b) (ha : Twisted a) (hb : Twisted b)
    (h : Preserves a b φ) : Local a b φ := by
  intro x hx src hit
  obtain ⟨f,cf,e⟩ := lift ha hb hx φ (φ.continuousAt src) hit
  have sm := (h x hx src f cf e.self_of_nhds.1 (e.mono (fun _ hy => hy.2))).1
  have on := ((localChart ha q).continuousAt hx).eventually (φ.open_source.eventually_mem src)
  have op := (band_open.eventually_mem hx).and
    (on.and ((sm.eventually (by norm_num)).and e.eventually_nhds))
  obtain ⟨ε,hε,inc⟩ := Metric.mem_nhds_iff.mp op
  have data (y) (hy : y ∈ Metric.ball x ε) := inc hy
  have left := fun y hy => (data y hy).1
  have tgt := fun y hy => (data y hy).2.2.2.self_of_nhds.1
  have met (y) (hy : y ∈ Metric.ball x ε) := (h y (left _ hy) (data y hy).2.1 f
    (data y hy).2.2.1.continuousAt (tgt y hy) ((data y hy).2.2.2.mono (fun _ ht => ht.2))).2
  have bij (y) (hy : y ∈ Metric.ball x ε) : Function.Bijective (D f y) := by
    have inj : Function.Injective (D f y) := by
      intro z t eq
      apply sub_eq_zero.mp
      apply AdSNormal.nondegenerate (fa.reg (left y hy)) (fa.sym (left y hy))
      intro u
      rw [met y hy,map_sub,eq,sub_self,map_zero,LinearMap.zero_apply]
    exact ⟨inj,LinearMap.surjective_of_injective (f := (D f y).toLinearMap) inj⟩
  refine ⟨Metric.ball x ε,f,Metric.mem_ball_self hε,?_,
    fun y hy => (data y hy).2.2.2.self_of_nhds.2⟩
  exact ⟨⟨Metric.isOpen_ball,fun _ hy => fa.reg (left _ hy),fun _ hy => fb.reg (tgt _ hy),
    fun _ hy => (data _ hy).2.2.1.of_le (by norm_num),bij,met⟩,
    (convex_ball x ε).isConnected ⟨x,Metric.mem_ball_self hε⟩,
    left,tgt,fun _ hy => (data _ hy).2.2.1,fun _ hy => fa _ (left _ hy),
    fun _ hy => fb _ (tgt _ hy)⟩

theorem compact (q : (ZMod m)ˣ) : CompactSpace (Horizon q) := by
  have c := isCompact_range ((orbit_cont q).comp Orbit.cover_cont)
  rw [((orbit_surj q).comp Orbit.cover_surj).range_eq] at c
  exact ⟨c⟩

theorem tube {U : Set (Spacetime q)} (op : IsOpen U)
    (leaf : ∀ y : Horizon q, (X,Y,y) ∈ U) :
    ∃ W : Set (Spacetime q), IsOpen W ∧ (∀ y : Horizon q, (X,Y,y) ∈ W) ∧
      ∀ z ∈ W, ∀ y : Horizon q, (z.1,z.2.1,y) ∈ U := by
  have : CompactSpace (Horizon q) := compact q
  let g := fun p : (ℝ × ℝ) × Horizon q => (p.1.1,p.1.2,p.2)
  have sub : {(X,Y)} ×ˢ (univ : Set (Horizon q)) ⊆ g ⁻¹' U := by
    rintro ⟨p,z⟩ ⟨e,_⟩
    rw [mem_singleton_iff] at e
    change p = (X,Y) at e
    subst p; exact leaf z
  obtain ⟨W,V,ho,_,hw,hv,h⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ (op.preimage (by unfold g; fun_prop)) sub
  refine ⟨(fun z : Spacetime q => (z.1,z.2.1)) ⁻¹' W,ho.preimage (by fun_prop),
    fun _ => hw (mem_singleton _),?_⟩
  exact fun z hz y => h (show ((z.1,z.2.1),y) ∈ W ×ˢ V from ⟨hz,hv (mem_univ y)⟩)

theorem nearby (ha : Twisted a) (hb : Twisted b) {U : Set (Spacetime q)} (op : IsOpen U)
    (leaf : ∀ y : Horizon q, (X,Y,y) ∈ U) (sub : U ⊆ φ.source) :
    ∃ V R, Complete φ V R ∧ Meets a b φ V R ∧ ∀ y : Horizon q, (V,R,y) ∈ U := by
  obtain ⟨W,ow,here,j⟩ := tube op leaf
  have inc : W ⊆ φ.source := fun z hz => sub (j z hz z.2.2)
  have nw : W.Nonempty := ⟨_,here (orbit q (initial 0))⟩
  obtain ⟨p,hp,rp⟩ := (ambient ha q).dense.inter_open_nonempty W ow nw
  let A := W ∩ projection a q '' band
  have na : (φ '' A).Nonempty := ⟨_,_,⟨hp,rp⟩,rfl⟩
  have oa : IsOpen (φ '' A) :=
    φ.isOpen_image_of_subset_source (ow.inter (ambient ha q).isOpen) (inter_subset_left.trans inc)
  obtain ⟨_,⟨z,⟨hz,⟨x,hx,rfl⟩⟩,rfl⟩,h⟩ :=
    (ambient hb w).dense.inter_open_nonempty (φ '' A) oa na
  exact ⟨v x,r x,fun _ => sub (j _ hz _),⟨x,hx,rfl,rfl,h⟩,j _ hz⟩

#print axioms Preserves.local_lifts
#print axioms compact
#print axioms tube
#print axioms nearby
end PC3461.Throat
end
