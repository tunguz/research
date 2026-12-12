import MatchStart
import MatchEnergy

/- Use the four unscaled data Q,G,P,Q' at a fixed volume position.
Including Q' lets us recover the slope of the right axis simultaneously
with the two endpoint values and the remaining coordinate displacement. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 500000
noncomputable section
namespace PC3461.Match
open AdSResponse AdSSection
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod

def datum (K : ℝ) (v : S) : Input := (v.1.2.2.2,v.1.1,v.1.2.1,v.1.2.2.1,K)
def measure (F : Input → S) (p : Input) := datum p.2.2.2.2 (F p)

/-- An analytic chart from a neighborhood of a regular axis into
observation space. All domains are open, and may be different at
different axes. The trajectory only needs to exist on its own segment. -/
structure Reader where
  F : Input → S
  I : Input → Input
  U : Set Input
  V : Set Input
  source : IsOpen U
  target : IsOpen V
  analytic : ∀ p ∈ U, AnalyticAt ℝ F p
  inverse : ∀ p ∈ V, AnalyticAt ℝ I p
  left : ∀ p ∈ U, I (measure F p)=p
  right : ∀ p ∈ V, measure F (I p)=p
  maps : MapsTo I V U
  initial : ∀ b, (0,b) ∈ U → F (0,b)=axis b
  valid : ∀ p ∈ U, 0<p.1 → Launch p.2 (fun x => F (x,p.2)) p.1
  sign : ∀ p ∈ U, 0<side (F p)

def Reader.base (d : Reader) : Set Data := {a | ((0:ℝ),a) ∈ d.U ∩ d.V}

theorem Reader.opened (d : Reader) : IsOpen d.base :=
  (d.source.inter d.target).preimage (show Continuous (fun b : Data => ((0:ℝ),b)) by fun_prop)

theorem inverse {a : Data} (h : positive a) : ∃ d : Reader, a ∈ d.base := by
  obtain ⟨F,ε,he,g⟩ := start h
  obtain ⟨z,d,an,_⟩ := g a (mem_ball_self he)
  have ai := an 0 ⟨neg_lt_zero.mpr he,he⟩
  have m : AnalyticAt ℝ (measure F) (0,a) := by
    unfold measure datum
    fun_prop
  have j : ∀ᶠ b in 𝓝 a, measure F (0,b)=(0,b) := by
    filter_upwards [ball_mem_nhds a he] with b hb
    simp [measure,datum,(g b hb).1,axis]
  have r : deriv (fun x => (measure F (x,a)).1) 0 ≠ 0 := d.deriv.trans_ne h.2.2.ne'
  obtain ⟨I,i,l,v⟩ := AdSInverse.invert m j r
  have init : I (0,a)=(0,a) := by simpa only [j.self_of_nhds] using l.self_of_nhds
  let U := interior {p | AnalyticAt ℝ F p ∧ I (measure F p) = p ∧
    0<side (F p) ∧ F (0,p.2)=axis p.2 ∧
    (0<p.1 → Launch p.2 (fun x => F (x,p.2)) p.1)}
  let V := interior {p | AnalyticAt ℝ I p ∧ measure F (I p)=p ∧ I p ∈ U}
  have u : ((0:ℝ),a) ∈ U := by
    have cs : ContinuousAt (side ∘ F) (0,a) := by
      unfold side Function.comp
      fun_prop
    have b : 0 < (side ∘ F) (0,a) := by simpa only [Function.comp_apply,z,side,axis,
      add_zero,sub_zero] using h.2.2
    apply mem_interior_iff_mem_nhds.mpr
    change ∀ᶠ p in 𝓝 ((0:ℝ),a), _
    filter_upwards [ai.eventually_analyticAt,l,cs.eventually (lt_mem_nhds b),
      ball_mem_nhds ((0:ℝ),a) he] with p af lp sp hp
    rw [mem_ball,Prod.dist_eq,max_lt_iff] at hp
    have t : |p.1| < ε := by simpa only [Real.dist_eq,sub_zero] using hp.1
    have k := g p.2 hp.2
    exact ⟨af,lp,sp,k.1,fun q => k.2.2.2 _ ⟨q,(abs_lt.mp t).2⟩⟩
  have w : ((0:ℝ),a) ∈ V := by
    have b : I (0,a) ∈ U := init.symm ▸ u
    exact mem_interior_iff_mem_nhds.mpr
      (i.eventually_analyticAt.and (v.and (i.continuousAt.eventually
        (isOpen_interior.eventually_mem b))))
  let D : Reader :=
    { F := F
      I := I
      U := U
      V := V
      source := isOpen_interior
      target := isOpen_interior
      analytic := fun _ hp => (interior_subset hp).1
      inverse := fun _ hp => (interior_subset hp).1
      left := fun _ hp => (interior_subset hp).2.1
      right := fun _ hp => (interior_subset hp).2.1
      maps := fun _ hp => (interior_subset hp).2.2
      initial := fun _ hp => (interior_subset hp).2.2.2.1
      valid := fun _ hp => (interior_subset hp).2.2.2.2
      sign := fun _ hp => (interior_subset hp).2.2.1 }
  exact ⟨D,u,w⟩

#print axioms inverse
end PC3461.Match
end
