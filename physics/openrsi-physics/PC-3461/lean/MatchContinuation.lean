import MatchJoin
import MatchStart

/- Every finite regular segment can be traversed with analytically
varying endpoint. We propagate by continuous induction along the
actual trajectory, with no common a priori step size. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 500000
noncomputable section
namespace PC3461.Match
open AdSResponse AdSSection
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod

def Reach (a : Data) (x : ℝ) :=
  AnalyticAt ℝ (fun b => shot b x) a ∧ ∀ᶠ b in 𝓝 a, Can b x

variable {a : Data} {x y u ε : ℝ} {w : ℝ → S} {z : Param} {F : Time → S}

theorem first (p : positive a) (hx : 0<x) : ∃ s ∈ Ioc 0 x, Reach a s := by
  obtain ⟨f,e,he,d⟩ := start p
  obtain ⟨s,hs,m⟩ := exists_between (lt_min he hx)
  have b := (lt_min_iff.mp m).1
  have h : AnalyticAt ℝ (fun y => f (s,y)) a :=
    ((d a (mem_ball_self he)).2.2.1 s ⟨(neg_lt_zero.mpr he).trans hs,b⟩).comp
      (f:=fun y => (s,y)) (analyticAt_const.prod analyticAt_id)
  have k : ∀ᶠ y in 𝓝 a, Launch y (fun x => f (x,y)) s :=
    (isOpen_ball.eventually_mem (mem_ball_self (x:=a) he)).mono fun y hy => (d y hy).2.2.2 s ⟨hs,b⟩
  exact ⟨s,⟨hs,(lt_min_iff.mp m).2.le⟩,h.congr (k.mono fun _ j => j.shot.symm),
    k.mono fun _ j => ⟨_,j⟩⟩

theorem Step.travel (s : Step F z ε) (d : Can a x) (h : (a.2.2.2,shot a x) ∈ ball z ε)
    (le : x ≤ y) (lt : y-x<ε) : Can a y ∧ shot a y=F (y-x,a.2.2.2,shot a x) := by
  obtain ⟨w,hw⟩ := d
  let v := fun t => F (t-x,a.2.2.2,shot a x)
  have b : w x=v x := by
    unfold v
    rw [sub_self,s.initial _ h]
    exact hw.shot.symm
  refine hw.extend_shot le ?_ b
  intro t ht
  have dt : t-x ∈ Ioo (-ε) ε := ⟨by linarith [ht.1,s.radius],by linarith [ht.2]⟩
  have j := s.flow _ h _ dt
  exact ⟨j.1,by simpa only [Function.comp_def,one_smul] using!
    (j.2.scomp t ((hasDerivAt_id' t).sub_const x))⟩

theorem Reach.next (h : Reach a x) (s : Step F z ε) (m : (a.2.2.2,shot a x) ∈ ball z ε)
    (le : x ≤ y) (lt : y-x<ε) : Reach a y := by
  let j := fun b : Data => (b.2.2.2,shot b x)
  have k : AnalyticAt ℝ j a := by
    have u := h.1
    unfold j
    fun_prop
  have d : y-x ∈ Ioo (-ε) ε := ⟨by linarith [s.radius],lt⟩
  have p := (s.analytic _ m _ d).comp (f:=fun b => (y-x,j b)) (analyticAt_const.prod k)
  have l : ∀ᶠ b in 𝓝 a, Can b y ∧ shot b y=F (y-x,j b) := by
    filter_upwards [h.2,k.continuousAt.eventually (isOpen_ball.eventually_mem m)] with b hb mb
    exact s.travel hb mb le lt
  exact ⟨p.congr (l.mono fun _ e => e.2.symm),l.mono fun _ e => e.1⟩

theorem Launch.reach (h : Launch a w x) : Reach a x := by
  obtain ⟨r,hr,k⟩ := first h.pos h.time
  let B := {y | Reach a y}
  let U := B ∩ Icc r x
  have base : r ∈ U := ⟨k,left_mem_Icc.mpr hr.2⟩
  have ne : U.Nonempty := ⟨r,base⟩
  have bd : BddAbove U := bddAbove_Icc.mono inter_subset_right
  have closed : sSup U ∈ B := by
    let t := sSup U
    have ht : t ∈ Ioc 0 x :=
      ⟨hr.1.trans_le (le_csSup bd base),csSup_le ne fun _ i => i.2.2⟩
    obtain ⟨f,e,s⟩ := step (y:=(a.2.2.2,w t)) (h.flow t ht).1
    have c : ContinuousAt (fun y => (a.2.2.2,w y)) t :=
      continuousAt_const.prodMk (h.flow t ht).2.continuousAt
    have n : ∀ᶠ y in 𝓝 t, (a.2.2.2,w y) ∈ ball (a.2.2.2,w t) e ∧ t-e < y :=
      (c.eventually (ball_mem_nhds _ s.radius)).and (lt_mem_nhds (by linarith [s.radius]))
    obtain ⟨y,⟨hy,ny⟩,i⟩ := mem_closure_iff_nhds.mp (csSup_mem_closure ne bd) _ n
    have l := (h.shrink (hr.1.trans_le i.2.1) i.2.2).shot
    rw [← l] at hy
    exact Reach.next i.1 s hy (le_csSup bd i) (by change t-y<e; linarith)
  refine mem_of_csSup_mem_of_forall_exists_gt (s:=B) closed k hr.2 ?_
  intro y i
  have ht : y ∈ Ioc 0 x := ⟨hr.1.trans_le i.2.1,i.2.2.le⟩
  obtain ⟨f,e,s⟩ := step (y:=(a.2.2.2,w y)) (h.flow y ht).1
  obtain ⟨t,l,d⟩ := exists_between (lt_min i.2.2 (lt_add_of_pos_right y s.radius))
  obtain ⟨m,o⟩ := lt_min_iff.mp d
  refine ⟨t,Reach.next i.1 s ?_ l.le (by linarith),l,m.le⟩
  rw [(h.shrink ht.1 ht.2).shot]
  exact mem_ball_self s.radius

theorem analytic_shot (d : Can a x) : AnalyticAt ℝ (fun b => shot b x) a :=
  d.choose_spec.reach.1

theorem can_open (x : ℝ) : IsOpen {a | Can a x} :=
  isOpen_iff_mem_nhds.mpr fun _ d => (show Can _ x from d).choose_spec.reach.2

#print axioms Launch.reach
#print axioms analytic_shot
#print axioms can_open
end PC3461.Match
end
