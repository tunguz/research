import MatchLocalEstimate

/- All complete continuations measured sufficiently near a fixed
axis enter the same inverse chart. This is an open neighborhood of
the axis state, not a compactness assumption on the family. -/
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

def Guard (d : Reader) (z : Param) :=
  ∀ (b : Data) (w : ℝ → S) (x : ℝ), Tail b w x → (b.2.2.2,w x)=z → (x,b) ∈ d.U

variable {d : Reader} {a : Data}

theorem guard_near (p : positive a) (u : a ∈ d.base) :
    ∀ᶠ z in 𝓝 (axisState a), Guard d z := by
  let c := min (a.2.2.1/2) 1
  have h : 0<c := lt_min (half_pos p.2.2) one_pos
  have l : c<a.2.2.1 := lt_of_le_of_lt (min_le_left _ _) (half_lt_self p.2.2)
  have i : Continuous (fun y : Input => (y.1,expData y.2)) := by unfold expData; fun_prop
  have b : ((center (axisState a)).1,expData (center (axisState a)).2) ∈ d.U := by
    change ((0:ℝ),expData (logData a)) ∈ _
    rw [exp_log p]
    exact u.1
  obtain ⟨ε,he,m⟩ := Metric.mem_nhds_iff.mp
    ((i.continuousAt (x:=center (axisState a))).eventually (d.source.eventually_mem b))
  have fe : ContinuousAt (error c) (axisState a) := by unfold error; fun_prop
  have z : error c (axisState a)<ε/2 := by simpa [error,axisState,axis] using half_pos he
  filter_upwards [small_near p h l,fe.eventually (gt_mem_nhds z),
    (center_cont p).eventually (ball_mem_nhds _ (half_pos he))] with y hy dy cy
  intro g w x tail eq
  subst y
  have s : Short g w x c := ⟨tail,h,hy⟩
  have q := s.estimate (min_le_right _ _)
  have j : (x,logData g) ∈ ball (center (axisState a)) ε := by
    rw [mem_ball]
    have e := dist_triangle (x,logData g) (center (g.2.2.2,w x)) (center (axisState a))
    rw [dist_comm (x,logData g) (center (g.2.2.2,w x))] at e
    exact e.trans_lt ((add_lt_add (q.trans_lt dy) (mem_ball.mp cy)).trans_eq (add_halves ε))
  have r : (x,expData (logData g)) ∈ d.U := m j
  rwa [exp_log tail.pos] at r

#print axioms guard_near
end Local
end PC3461.Match
end
