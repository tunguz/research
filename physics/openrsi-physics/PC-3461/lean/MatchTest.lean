import MatchInverse
import MatchContinuation
import MatchGluing

/- The open domain of an analytic scalar test uses only initial-value
evolution to a specified x, a fixed short right-axis reader, and strict
inequalities. The right endpoint values are outputs of the test. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 500000
noncomputable section
namespace PC3461.Match
open AdSResponse AdSSection
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod

abbrev Triple := ℝ × ℝ × ℝ

def input (a : Triple) : Data := (a.1,a.2.1,1,a.2.2)
def left (x : ℝ) (a : Triple) : S := shot (input a) x
def observed (x : ℝ) (a : Triple) := datum a.2.2 (rev (left x a))

namespace Reader

def restored (d : Reader) (x : ℝ) (a : Triple) := d.I (observed x a)
def output (d : Reader) (x : ℝ) (a : Triple) :=
  ((d.restored x a).2.1,(d.restored x a).2.2.1)
def residual (d : Reader) (x : ℝ) (a : Triple) :=
  difference (Match.left x a) + difference (d.F (d.restored x a))

def domain (d : Reader) (x : ℝ) : Set Triple :=
  {a | 0<a.2.2 ∧ Can (input a) x ∧ side (Match.left x a)<0 ∧
    observed x a ∈ d.V ∧ 0<(d.restored x a).1}

variable {x : ℝ} {a : Triple} {d : Reader}

theorem regularity (h : a ∈ d.domain x) :
    AnalyticAt ℝ (Match.left x) a ∧ AnalyticAt ℝ (observed x) a ∧
      AnalyticAt ℝ (d.restored x) a := by
  have l : AnalyticAt ℝ (Match.left x) a := (analytic_shot h.2.1).comp
    (f:=input) (by unfold input; fun_prop)
  have u : AnalyticAt ℝ (observed x) a := by
    unfold observed datum rev
    fun_prop
  exact ⟨l,u,(d.inverse _ h.2.2.2.1).comp u⟩

theorem domain_open (d : Reader) (x : ℝ) : IsOpen (d.domain x) := by
  apply isOpen_iff_mem_nhds.mpr
  intro a h
  obtain ⟨l,u,i⟩ := regularity h
  have k : ContinuousAt (fun y : Triple => y.2.2) a := by fun_prop
  have v : ContinuousAt input a := by unfold input; fun_prop
  have m : ContinuousAt (fun y => side (Match.left x y)) a := by
    have c := l.continuousAt
    unfold side
    fun_prop
  exact (k.eventually (lt_mem_nhds h.1)).and
    ((v.eventually ((can_open x).eventually_mem h.2.1)).and
      ((m.eventually (gt_mem_nhds h.2.2.1)).and
        ((u.continuousAt.eventually (d.target.eventually_mem h.2.2.2.1)).and
          (i.continuousAt.fst.eventually (lt_mem_nhds h.2.2.2.2)))))

theorem residual_analytic (d : Reader) (x : ℝ) :
    AnalyticOnNhd ℝ (d.residual x) (d.domain x) := by
  intro a h
  obtain ⟨l,_,i⟩ := regularity h
  have f : AnalyticAt ℝ (fun y => d.F (d.restored x y)) a :=
    (d.analytic _ (d.maps h.2.2.2.1)).comp (f:=d.restored x) i
  have m : ∀ z, AnalyticAt ℝ difference z := by intro z; unfold difference; fun_prop
  exact ((m _).comp l).add ((m _).comp f)

theorem output_analytic (d : Reader) (x : ℝ) :
    AnalyticOnNhd ℝ (d.output x) (d.domain x) := by
  intro a h
  have i := (regularity h).2.2
  unfold output
  fun_prop

theorem accept (h : a ∈ d.domain x) (z : d.residual x a=0) :
    Negative.Opposite a.2.2 (a.1,a.2.1) (d.output x a) := by
  let p := d.restored x a
  let l := Match.left x a
  let r := d.F p
  have j : p ∈ d.U := d.maps h.2.2.2.1
  have o : datum p.2.2.2.2 r = datum a.2.2 (rev l) := d.right _ h.2.2.2.1
  simp only [datum,rev,Prod.mk.injEq] at o
  obtain ⟨q,g,b,m,k⟩ := o
  have e : l.1=(rev r).1 :=
    Prod.ext g.symm (Prod.ext b.symm (Prod.ext (by simp [rev,m]) q.symm))
  obtain ⟨w,hw⟩ := h.2.1
  have s : w x=l := hw.shot.symm
  have t := d.valid _ j h.2.2.2.2
  have el : energy a.2.2 l = 0 := by rw [← s]; exact hw.energy
  have er : energy a.2.2 r = 0 := by rw [← k]; exact t.energy
  have eq := (scalar_iff el er e h.2.2.1 (d.sign _ j)).mp z
  exact glue hw t k (s.trans eq) rfl h.1

#print axioms domain_open
#print axioms residual_analytic
#print axioms output_analytic
#print axioms accept
end Reader
end PC3461.Match
end
