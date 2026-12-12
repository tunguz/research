import PairAxes

/- A local isometry of horizon data on any regular open set determines
all three profiles up to a single simultaneous reversal. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace PC3461.Pair
open Global AdSGeometry

variable {a b : Space} {x : Pair.T} {f : Pair.T → Pair.T}

theorem Local.patch (fa : Full a) (fb : Full b) (ha : Twisted a) (hb : Twisted b)
    (h : Local a b f x) :
    ∃ s : Set E, Cone.inc x ∈ s ∧ PatchIso a b s (extend f) := by
  have near : ∀ᶠ y in 𝓝 (Cone.inc x), Local a b f (Cone.tail y) :=
    Cone.tail.continuous.continuousAt.eventually h.near
  obtain ⟨ε,hp,inc⟩ := Metric.mem_nhds_iff.mp near
  let s := Metric.ball (Cone.inc x) ε
  have here : Cone.inc x ∈ s := Metric.mem_ball_self hp
  have data (y : E) (hy : y ∈ s) : Local a b f (Cone.tail y) := inc hy
  have sm (y : E) (hy : y ∈ s) : ContDiffAt ℝ 3 (extend f) y :=
    ext_smooth (data _ hy).smooth
  have src (y : E) (hy : y ∈ s) : y ∈ band := (data y hy).left
  have tgt (y : E) (hy : y ∈ s) : extend f y ∈ band := (data y hy).right
  have met (y : E) (hy : y ∈ s) := Local.metrical (x:=y) fa fb ha hb (data _ hy)
  refine ⟨s,here,⟨Metric.isOpen_ball,fun _ hy => fa.reg (src _ hy),fun _ hy => fb.reg (tgt _ hy),
    fun _ hy => (sm _ hy).of_le (by norm_num),?_,met⟩,
    (convex_ball _ _).isConnected ⟨_,here⟩,src,tgt,sm,fun _ hy => fa _ (src _ hy),
    fun _ hy => fb _ (tgt _ hy)⟩
  intro y hy
  have inj : Function.Injective (AdSGeometry.D (extend f) y) := by
    intro u v e
    apply sub_eq_zero.mp
    apply AdSNormal.nondegenerate (fa.reg (src _ hy)) (fa.sym (src _ hy))
    intro z
    rw [met y hy,map_sub,e,sub_self,map_zero,LinearMap.zero_apply]
  exact ⟨inj,LinearMap.surjective_of_injective (f := (AdSGeometry.D (extend f) y).toLinearMap) inj⟩

theorem Local.profiles (fa : Full a) (fb : Full b) (ha : Twisted a) (hb : Twisted b)
    (h : Local a b f x) :
    a.K = b.K ∧ ∃ u : ℝ, u^2 = 1 ∧ Same u a.G a.P a.Q b.G b.P b.Q := by
  obtain ⟨s,_,iso⟩ := h.patch fa fb ha hb
  obtain ⟨kk,u,sg,same,_⟩ := rigid iso (Real.sqrt_pos.mpr ha.pos).ne' ha.law
  exact ⟨kk,u,sg,same⟩

#print axioms Local.patch
#print axioms Local.profiles
end PC3461.Pair
end
