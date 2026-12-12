import ActionOrientation
import ActionSingular

/- If a stabilizer contains a reflection, a commuting rotation in
it has order at most two. A one-parameter subgroup would have to
become trivial. Hence every non-principal rank-one orbit already
has the oriented normal form. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
namespace PC3461.Action
open LensTorus
variable {H : Type*} [TopologicalSpace H] [AddAction Torus H] {p : H}
  {a : Normal p} {s t : Torus}

theorem Normal.orthogonal (a : Normal p) (ht : t +ᵥ p=p) : Orthogonal (R a.chart t) := a.metric _ ht

variable [ContinuousVAdd Torus H]

theorem Normal.sign_add (a : Normal p) (hs : s +ᵥ p=p) (ht : t +ᵥ p=p) :
    parity (R a.chart (s+t)) = parity (R a.chart s)*parity (R a.chart t) := by
  rw [parity,a.R_add hs ht,a.R_add hs ht,a.R_add hs ht,volume_scale]
  rfl

variable [T2Space H] [PreconnectedSpace H]

theorem Geometry.involutive (g : Geometry H) (a : Normal p) (ht : t +ᵥ p=p)
    (n : parity (R a.chart t) = -1) : t+t=0 := by
  obtain ⟨v,hv⟩ := g.has_velocity a
  obtain ⟨b,e⟩ := Frame.exists_frame hv
  have m := size_pos hv
  have fix : R a.chart t b.e=b.e := by
    have d := a.R_fix ht v
    have h : size (velocity a.chart v) • R a.chart t b.e = size (velocity a.chart v) • b.e :=
      (map_smul _ _ _).symm.trans ((congrArg _ e.symm).trans (d.trans e))
    exact smul_right_injective T m.ne' h
  have flip : ¬ Special (R a.chart t) := by
    intro h
    have e := h.volume (1,0) (0,1) (0,Complex.I)
    change parity _ = _ at e
    rw [n] at e
    norm_num [dot,cross] at e
  apply g.faithful a (by rw [add_vadd,ht,ht])
  intro x
  rw [a.R_add ht ht]
  exact (a.orthogonal ht).reflected b flip fix x

theorem Geometry.singular_oriented (g : Geometry H) (a : Normal p)
    (i : ¬ Function.Injective (velocity a.chart)) : Oriented a := by
  obtain ⟨w,y,e,ne⟩ := Function.not_injective_iff.mp i
  let v := w-y
  have hv : v ≠ 0 := sub_ne_zero.mpr ne
  have f : ∀ u, flow v u +ᵥ p=p := a.kernel.mp (by rw [show v=w-y from rfl,map_sub,e,sub_self])
  have h (u : ℝ) : parity (R a.chart (flow v u))=1 := by
    rw [show u=u/2+u/2 by ring,flow_add,a.sign_add (f _) (f _),← sq]
    exact (a.orthogonal (f _)).square
  intro t ht
  by_contra n
  have flip := (a.orthogonal ht).neg n
  obtain ⟨u,hu⟩ := nontrivial hv
  have m : parity (R a.chart (t+flow v (u/2))) = -1 := by
    rw [a.sign_add ht (f _),flip,h,mul_one]
  have sq := g.involutive a (show (t+flow v (u/2)) +ᵥ p=p by rw [add_vadd,f,ht]) m
  rw [add_add_add_comm,g.involutive a ht flip,zero_add,← flow_add,show u/2+u/2=u by ring] at sq
  exact hu sq

#print axioms Normal.sign_add
#print axioms Geometry.involutive
#print axioms Geometry.singular_oriented
end PC3461.Action
end
