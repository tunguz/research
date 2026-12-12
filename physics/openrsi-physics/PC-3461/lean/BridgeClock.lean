import IntrinsicVacuum
import OrbitResolution

/- Use normalized volume to parametrize the geometric section, retaining both primitive stabilizers. -/
open Set Matrix Filter Topology BiaxialHorizon
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace PC3461.Bridge
open PC3461.Field LensTorus Polar Walk Orbit Global AdSGeometry
variable {H : Type*} [TopologicalSpace H] [AddAction Torus H]
    {a : Data H} {d : Line.Model H} {k : Track a d}
    {A : MetricAtlas H} {Λ : ℝ} {F : H → ℝ}

def time (k : Track a d) (x : Segment) :=
  k.raw.distance (Norm.Frame.φ 0 k.raw.b x.val)

def index (k : Track a d) (t : ℝ) :=
  Norm.Frame.ψ 0 k.raw.b (k.raw.volume t)

variable (g : k.raw.Geometry) {e : OrbitData} (p : Norm.Frame Λ 0 k.raw.b e)
    {P Q : Rod} (l : Line.AxisAt (k.path 0) P) (r : Line.AxisAt (k.path k.L) Q)
include g p

theorem on_time (x : Segment) :
    time k x ∈ Icc 0 k.L ∧ index k (time k x) = x.val := by
  obtain ⟨i,h⟩ := g.covers ((p.closed _).mpr x.property)
  exact ⟨i,by rw [index,time,h,p.left]⟩

theorem clock {t : ℝ} (ht : t ∈ Icc 0 k.L) :
    ∃ x : Segment, time k x=t ∧ x.val=index k t := by
  have i : index k t ∈ I := by
    rw [← p.closed,index,p.right,← g.closed_image]
    exact mem_image_of_mem _ ht
  refine ⟨⟨_,i⟩,?_,rfl⟩
  change k.raw.distance (Norm.Frame.φ _ _ (index k t))=t
  rw [index,p.right,g.inverse ht]

theorem path_cont : Continuous (fun x : Segment => k.path (time k x)) := by
  have c : Continuous (time k) := g.inverse_cont.comp_continuous
    (show Continuous (fun x : Segment => Norm.Frame.φ 0 k.raw.b x.val) by
      unfold Norm.Frame.φ; fun_prop) fun x => (p.closed _).mpr x.property
  exact k.path_cont.comp_continuous c fun x => (on_time g p x).1

def timed : Diagram P Q H where
  prim₁ := l.1
  prim₂ := r.1
  path x := k.path (time k x)
  cont := path_cont g p
  meets y := by
    obtain ⟨x,e,_⟩ := clock g p (k.ran (d.σ y))
    refine ⟨x,(d.quotient.fibers _ _).mp ?_⟩
    rw [k.project,e,k.back]
  separates x y t ht := by
    have e := (d.quotient.fibers _ _).mpr ⟨t,ht⟩
    rw [k.project,k.project] at e
    have eq := congrArg k.ρ e
    rw [k.forward (on_time g p x).1,k.forward (on_time g p y).1] at eq
    exact Subtype.ext ((on_time g p x).2.symm.trans ((congrArg (index k) eq).trans
      (on_time g p y).2))
  interior x hx := k.free (g.inside ((p.opened _).mpr hx))
  left x hx := by
    rw [time,hx,Norm.Frame.first,g.at_left]
    exact l.2
  right x hx := by
    rw [time,hx,p.last,g.at_right]
    exact r.2

#print axioms on_time
#print axioms clock
#print axioms path_cont
end PC3461.Bridge
end
