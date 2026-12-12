import MatchContinuation
import MatchEnergy

/- Every smooth two-ended solution, even if only one-sided smoothness
is provided at the axes, is obtained by the two initial-value maps. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 500000
noncomputable section
namespace PC3461.Match
open AdSResponse AdSSection
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod

open AdSOrbit PositiveReduction
variable {g p q : ℝ → ℝ} {r x K : ℝ} {a : Data}

theorem original_flow (h : Negative.System (-1) 1 K 0 r g p q) (hx : x ∈ Ioo 0 r) :
    Flow K (state g p q) x := by
  have a := h.pg x (Ioo_subset_Icc_self hx)
  have b := h.pp x (Ioo_subset_Icc_self hx)
  have c := h.pq x hx
  have dg : HasDerivAt g (g x * (q x * (deriv g x/g x)) / q x) x :=
    (dif h.cg hx).congr_deriv (by field_simp)
  have dp : HasDerivAt p (p x * (q x * (deriv p x/p x)) / q x) x :=
    (dif h.cp hx).congr_deriv (by field_simp)
  refine ⟨⟨a,b,c⟩,(dg.prodMk (dp.prodMk ((h.acc _ hx).prodMk (dif h.cq hx)))).prodMk
    ((h.u _ hx).prodMk (h.v _ hx)) |>.congr_deriv ?_⟩
  refine Prod.ext (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))) (Prod.ext ?_ ?_)
  all_goals simp only [state,vector]; ring

theorem original (h : Negative.System (-1) 1 K 0 r g p q)
    (hg : g 0=a.1) (hp : p 0=a.2.1) (hk : K=a.2.2.2)
    (hs : derivWithin q (Icc 0 r) 0=a.2.2.1) (hx : x ∈ Ioo 0 r) :
    Can a x ∧ shot a x=state g p q x := by
  subst K
  have i := left_mem_Icc.mpr h.ordered.le
  have d : positive a := by
    rw [positive,← hg,← hp,← hs]
    exact ⟨h.pg _ i,h.pp _ i,h.la⟩
  have u : RightGerm a.1 a.2.1 a.2.2.1 a.2.2.2 r g p q := by
    refine ⟨h.ordered,h.cg.of_le (by simp),h.cp.of_le (by simp),h.cq.of_le (by simp),
      hg,hp,h.qa,hs,h.pg,h.pp,h.pq,?_,?_,?_⟩
    · exact fun y hy => (h.acc y hy).congr_deriv (by ring)
    · exact fun y hy => (h.u y hy).congr_deriv (by ring)
    exact fun y hy => (h.v y hy).congr_deriv (by ring)
  obtain ⟨t,ht,b⟩ := first d hx.1
  obtain ⟨w,hw⟩ := b.2.self_of_nhds
  obtain ⟨s,e,l⟩ := ((hw.profile u).and (Ioo_mem_nhdsGT ht.1)).exists
  have b := hw.shrink l.1 l.2.le
  exact b.extend_shot (l.2.le.trans ht.2)
    (fun y hy => original_flow h ⟨l.1.trans_le hy.1,hy.2.trans_lt hx.2⟩) e

theorem reverse_state (h : Negative.System (-1) 1 K 0 r g p q) (hx : x ∈ Ioo 0 r) :
    state g p q x =
    rev (state (fun t => g (0+r-t)) (fun t => p (0+r-t)) (fun t => q (0+r-t)) (r-x)) := by
  have e : 0+r-(r-x)=x := by ring
  have d (f : ℝ → ℝ) (df : HasDerivAt f (deriv f x) x) :
      deriv (fun t => f (0+r-t)) (r-x) = -deriv f x := by
    have a : HasDerivAt f (deriv f x) (0+r-(r-x)) := by rwa [e]
    simpa only [mul_neg_one] using! (a.comp (r-x) ((hasDerivAt_id' _).const_sub (0+r))).deriv
  simp only [state,rev,d _ (dif h.cg hx),d _ (dif h.cp hx),d _ (dif h.cq hx),
    e,neg_neg,neg_div,mul_neg]

theorem both (h : Negative.System (-1) 1 K 0 r g p q)
    (hg : g 0=a.1) (hp : p 0=a.2.1) (hk : K=a.2.2.2)
    (hs : derivWithin q (Icc 0 r) 0=a.2.2.1) :
    let b := (g r,p r,-derivWithin q (Icc 0 r) r,K)
    positive b ∧ ∀ x ∈ Ioo 0 r, Can a x ∧ Can b (r-x) ∧ shot a x=rev (shot b (r-x)) := by
  intro b
  have i := right_mem_Icc.mpr h.ordered.le
  refine ⟨⟨h.pg _ i,h.pp _ i,neg_pos.mpr h.lb⟩,?_⟩
  intro x hx
  obtain ⟨h',l,_⟩ := NegativeReversal.reflect h
  obtain ⟨u,v⟩ := original h hg hp hk hs hx
  have m : r-x ∈ Ioo 0 r := ⟨sub_pos.mpr hx.2,sub_lt_self _ hx.1⟩
  obtain ⟨c,d⟩ := original (a:=b) h' (by simp [b]) (by simp [b]) rfl l m
  exact ⟨u,c,by rw [v,d,reverse_state h hx]⟩

#print axioms both
end PC3461.Match
end
