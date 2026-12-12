import MatchUnique

/- Join two regular vector solutions where their values agree. A
one-sided derivative argument allows us to work with an endpoint
of an interval of existence. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 500000
noncomputable section
namespace PC3461.Match
open AdSResponse AdSSection
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod

def splice (w v : ℝ → S) (x t : ℝ) : S := if t ≤ x then w t else v t

variable {w v : ℝ → S} {x y t K : ℝ} {a : Data}

theorem splice_left (w v : ℝ → S) (h : t<x) :
    splice w v x =ᶠ[𝓝 t] w :=
  (gt_mem_nhds h).mono fun _ ht => ite_eq_left ht.le

theorem splice_right (w v : ℝ → S) (h : x<t) :
    splice w v x =ᶠ[𝓝 t] v :=
  (lt_mem_nhds h).mono fun _ ht => ite_eq_right ht.not_ge

theorem Flow.congr (h : Flow K w t) (e : v =ᶠ[𝓝 t] w) : Flow K v t := by
  rw [Flow,e.self_of_nhds]
  exact ⟨h.1,h.2.congr_of_eventuallyEq e⟩

theorem Flow.splice (h : Flow K w x) (d : Flow K v x) (e : w x=v x) :
    Flow K (Match.splice w v x) x := by
  have b : Match.splice w v x x=w x := ite_eq_left le_rfl
  rw [Flow,b]
  have l : HasDerivWithinAt (Match.splice w v x) (vector K (w x)) (Iic x) x :=
    h.2.hasDerivWithinAt.congr (fun _ ht => ite_eq_left ht) b
  have r : HasDerivWithinAt (Match.splice w v x) (vector K (w x)) (Ioi x) x := by
    rw [e]
    exact d.2.hasDerivWithinAt.congr (fun _ ht => ite_eq_right (not_le.mpr ht)) (b.trans e)
  exact ⟨h.1,(l.union r).hasDerivAt (by simp)⟩

theorem Launch.extend (h : Launch a w x) (xy : x ≤ y)
    (d : ∀ s ∈ Icc x y, Flow a.2.2.2 v s) (e : w x=v x) :
    Launch a (splice w v x) y := by
  have b := splice_left w v h.time
  refine ⟨h.time.trans_le xy,h.pos,b.self_of_nhds.trans h.start,h.germ.congr b.symm,
    h.slope.congr_of_eventuallyEq (b.mono fun _ l => congrArg (fun z => z.1.2.2.2) l),?_⟩
  intro t ht
  rcases lt_trichotomy t x with l|rfl|r
  · exact (h.flow _ ⟨ht.1,l.le⟩).congr (splice_left w v l)
  · exact (h.flow _ ⟨h.time,le_rfl⟩).splice (d _ ⟨le_rfl,xy⟩) e
  exact (d _ ⟨r.le,ht.2⟩).congr (splice_right w v r)

theorem Launch.extend_shot (h : Launch a w x) (xy : x ≤ y)
    (d : ∀ s ∈ Icc x y, Flow a.2.2.2 v s) (e : w x=v x) :
    Can a y ∧ Match.shot a y=v y := by
  have q := h.extend xy d e
  refine ⟨⟨_,q⟩,q.shot.trans ?_⟩
  rcases xy.eq_or_lt with rfl|lt
  · exact (show splice w v x x=w x from ite_eq_left le_rfl).trans e
  exact ite_eq_right lt.not_ge

#print axioms Flow.splice
#print axioms Launch.extend_shot
end PC3461.Match
end
