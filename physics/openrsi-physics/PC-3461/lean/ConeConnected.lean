import DiskAngles
import GlobalCommon

/- A connected domain stays connected after deleting a subset when
the remaining part of each sufficiently small chart is connected
and nonempty. This applies even when the deleting map only has
topological regularity at the omitted locus. -/
open Set Filter Topology Metric
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace PC3461.Cone

section General
variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]

def Through (A : Set Y) (x : Y) : Prop :=
  ∀ U ∈ 𝓝 x, ∃ W ∈ 𝓝 x, W ⊆ U ∧ IsConnected (W ∩ A)

theorem transfer {A : Set Y} {B : Set Z} {x : Y} (e : OpenPartialHomeomorph Y Z)
    (hx : x ∈ e.source) (h : Through A x)
    (eq : ∀ᶠ y in 𝓝 x, y ∈ A ↔ e y ∈ B) : Through B (e x) := by
  intro U hU
  have a := e.continuousAt hx
  obtain ⟨W,hW,sub,j⟩ := h _ (inter_mem (a hU) (inter_mem (e.open_source.mem_nhds hx) eq))
  refine ⟨e '' W,e.image_mem_nhds hx hW,image_subset_iff.mpr (fun _ hw => (sub hw).1),?_⟩
  have w : e '' W ∩ B = e '' (W ∩ A) := by
    ext z
    constructor
    · rintro ⟨⟨y,hy,rfl⟩,hz⟩
      exact ⟨_,⟨hy,(sub hy).2.2.mpr hz⟩,rfl⟩
    · rintro ⟨y,⟨hy,ha⟩,rfl⟩
      exact ⟨⟨_,hy,rfl⟩,(sub hy).2.2.mp ha⟩
  rw [w]
  exact j.image e (e.continuousOn.mono (fun _ hw => (sub hw.1).2.1))

theorem inherit {D A : Set Y} (c : IsConnected D) (sub : A ⊆ D)
    (h : ∀ y ∈ D, Through A y) :
    IsConnected A ∧ D ⊆ closure A := by
  have d : D ⊆ closure A := by
    intro y hy
    apply mem_closure_iff_nhds.mpr
    intro U hU
    obtain ⟨W,_,s,i⟩ := h y hy U hU
    exact i.nonempty.mono (fun _ hx => ⟨s hx.1,hx.2⟩)
  obtain ⟨y,hy⟩ := c.nonempty
  obtain ⟨_,_,_,ne⟩ := h _ hy univ univ_mem
  refine ⟨⟨ne.nonempty.mono inter_subset_right,?_⟩,d⟩
  intro U V ou ov cov un vn
  have cover : D ⊆ closure (A ∩ U) ∪ closure (A ∩ V) := by
    rw [← closure_union,← inter_union_distrib_left,inter_eq_self_of_subset_left cov]
    exact d
  obtain ⟨x,hx,u,v⟩ := isPreconnected_closed_iff.mp c.isPreconnected _ _
    isClosed_closure isClosed_closure cover
    (un.mono (fun _ hu => ⟨sub hu.1,subset_closure hu⟩))
    (vn.mono (fun _ hv => ⟨sub hv.1,subset_closure hv⟩))
  obtain ⟨W,hW,_,i⟩ := h x hx univ univ_mem
  obtain ⟨p,pw,pa,pu⟩ := mem_closure_iff_nhds.mp u W hW
  obtain ⟨q,qw,qa,qv⟩ := mem_closure_iff_nhds.mp v W hW
  exact (i.isPreconnected U V ou ov (inter_subset_right.trans cov)
    ⟨p,⟨pw,pa⟩,pu⟩ ⟨q,⟨qw,qa⟩,qv⟩).mono (fun _ hx => ⟨hx.1.2,hx.2⟩)
end General

open Disk
abbrev Box := ℝ × ℝ × Disk.Coord
def away : Set Box := {p | p.2.2.1 ≠ 0}

theorem punctured {r : ℝ} (hr : 0 < r) :
    IsConnected (ball (0:Base) r \ {0}) := by
  have rank : 1 < Module.rank ℝ Base := by
    rw [← Module.finrank_eq_rank]
    simp [Base,Module.finrank_prod]
  have h := (isConnected_Ioo hr).prod (isConnected_sphere rank 0 (by norm_num : (0:ℝ)≤1))
  let f : ℝ × Base → Base := fun p => p.1 • p.2
  have e : ball (0:Base) r \ {0} = f '' (Ioo 0 r ×ˢ sphere 0 1) := by
    ext z
    simp only [Set.mem_sdiff,mem_ball,dist_zero_right,mem_singleton_iff]
    constructor
    · rintro ⟨l,n⟩
      have nz := norm_pos_iff.mpr n
      refine ⟨(‖z‖,‖z‖⁻¹ • z),⟨⟨nz,l⟩,?_⟩,smul_inv_smul₀ nz.ne' _⟩
      rw [mem_sphere,dist_zero_right]
      simp [norm_smul,nz.ne']
    · rintro ⟨⟨a,b⟩,⟨⟨ha,hb⟩,hs⟩,rfl⟩
      have n : ‖b‖=1 := by simpa using hs
      have nf : ‖f (a,b)‖=a := by simp [f,norm_smul,n,abs_of_pos ha]
      rw [nf]
      exact ⟨hb,norm_pos_iff.mp (by rw [nf]; exact ha)⟩
  rw [e]
  exact h.image f (by unfold f; fun_prop)

theorem avoids (u v : ℝ) : Through away (u,v,0) := by
  intro U hU
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨ball (u,v,0) r,ball_mem_nhds _ hr,sub,?_⟩
  have e : ball ((u,v,0) : Box) r ∩ away =
      ball u r ×ˢ (ball v r ×ˢ ((ball (0:Base) r \ {0}) ×ˢ ball (0:ℝ) r)) := by
    ext x
    simp only [away,mem_inter_iff,mem_ofPred_eq,mem_ball,Prod.dist_eq,max_lt_iff,
      mem_prod,Set.mem_sdiff,mem_singleton_iff,Prod.fst_zero,Prod.snd_zero]
    tauto
  rw [e]
  exact (isConnected_ball hr).prod ((isConnected_ball hr).prod
    ((punctured hr).prod (isConnected_ball hr)))

#print axioms inherit
#print axioms transfer
#print axioms avoids
end PC3461.Cone
end
