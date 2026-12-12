import MatchLocalGuard

/- A complete continuation exists up to any reachable measurement
position. Apply the guard to its reflected final segment, forcing the
same reader to accept every such continuation. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 500000
noncomputable section
namespace PC3461.Match
open AdSResponse AdSSection
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod

namespace Local

def scene (x : ℝ) (a : Triple) : Param := (a.2.2,rev (left x a))

variable {a : Data} {g p q : ℝ → ℝ} {x r K : ℝ} {w : ℝ → S}

theorem inside (h : Negative.System (-1) 1 K 0 r g p q)
    (hg : g 0=a.1) (hp : p 0=a.2.1) (hk : K=a.2.2.2)
    (hs : derivWithin q (Icc 0 r) 0=a.2.2.1) (m : Can a x) : x<r := by
  by_contra! l
  obtain ⟨w,b⟩ := m
  have e : EqOn (Q w) q (Ioo 0 r) := by
    intro t ht
    have u := (b.shrink ht.1 (ht.2.le.trans l)).shot
    have v := (original h hg hp hk hs ht).2
    exact congrArg (fun z => z.1.2.2.2) (u.symm.trans v)
  have cw : ContinuousOn (Q w) (Icc 0 r) := (b.shrink h.ordered l).limit.fst.snd.snd.snd
  have v := e.of_subset_closure cw h.cq.continuousOn Ioo_subset_Icc_self
    (by rw [closure_Ioo h.ordered.ne])
  have d : 0<Q w r := (b.flow _ ⟨h.ordered,l⟩).1.2.2
  exact d.ne' ((v (right_mem_Icc.mpr h.ordered.le)).trans h.qb)

theorem tail (h : Negative.System (-1) 1 K 0 r g p q)
    (hg : g 0=a.1) (hp : p 0=a.2.1) (hk : K=a.2.2.2)
    (hs : derivWithin q (Icc 0 r) 0=a.2.2.1)
    (k : 0<K) (l : x<r) (d : Launch a w x) : Tail a w x := by
  refine ⟨d,hk ▸ k,?_⟩
  intro t ht
  have u := (d.shrink ht.1 ht.2).shot
  have m : t ∈ Ioo 0 r := ⟨ht.1,ht.2.trans_lt l⟩
  have v := (original h hg hp hk hs m).2
  have e : G w t=g t := congrArg (fun z => z.1.1) (u.symm.trans v)
  rw [e]
  exact NegativeBound.warp_lt h _ (Ioo_subset_Icc_self m)

theorem incoming {z : Triple} (h : Negative.Admissible z.1 z.2.1 z.2.2)
    (u : Can (input z) x) :
    ∃ a w y, Tail a w y ∧ (a.2.2.2,w y)=scene x z := by
  obtain ⟨k,r,g,p,q,b,hg,hp,s⟩ := h
  have i : x ∈ Ioo 0 r := ⟨u.choose_spec.time,inside b hg hp rfl s u⟩
  let a := (g r,p r,-derivWithin q (Icc 0 r) r,z.2.2)
  obtain ⟨_,⟨v,d⟩,e⟩ := (both (a:=input z) b hg hp rfl s).2 x i
  obtain ⟨br,l,_⟩ := NegativeReversal.reflect b
  have t := tail br (by simp) (by simp) rfl l k (sub_lt_self _ i.1) d
  refine ⟨_,_,_,t,Prod.ext rfl ?_⟩
  change v (r-x)=rev (shot (input z) x)
  rw [e,d.shot]
  simp [rev]

theorem necessary {z : Triple} {d : Reader} (h : Negative.Admissible z.1 z.2.1 z.2.2)
    (m : Can (input z) x) (p : Guard d (scene x z)) : d.residual x z=0 := by
  obtain ⟨a,w,y,h,e⟩ := incoming h m
  have u := p a w y h e
  have j : d.F (y,a)=w y := (d.valid _ u h.time).shot.symm.trans h.toLaunch.shot
  have f : observed x z = measure d.F (y,a) := by
    change datum (scene x z).1 (scene x z).2 = _
    rw [← e,measure,j]
  have l : w y=rev (left x z) := congrArg Prod.snd e
  rw [Reader.residual,Reader.restored,f,d.left _ u,j,l]
  simp [difference,rev]

#print axioms incoming
#print axioms necessary
end Local
end PC3461.Match
end
