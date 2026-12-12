import BifurcationMode
import BifurcationMismatch

/- The local matching graph after removing the known Kerr factor.
The ordinary shooting normalization and all physical restrictions are
retained in the open chart. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 250000
noncomputable section
namespace PC3461.Bifurcation
open AdSResponse AdSSection Match Negative
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod

def right (i : Index) (z : Triple) := (charts i.1).F (endData i z)
def terminalB (i : Index) (z : Triple) := bend (endData i z).2 (endData i z).1
def terminalW (i : Index) (z : Triple) := mode (endData i z).2 (endData i z).1

def determinant (i : Index) (z : Triple) :=
  terminalB i z*mode (input z) i.2 + terminalW i z*bend (input z) i.2

def Clear (i : Index) (z : Triple) :=
  pole (left i.2 z) (rev (right i z))≠0 ∧
  multiplier (left i.2 z) (rev (right i z)) (terminalB i z) (terminalW i z)≠0

variable {i : Index} {z : Triple}

theorem read (h : z ∈ domain i) :
    Can (input z) i.2 ∧ Can (endData i z).2 (endData i z).1 ∧
    (endData i z).2.2.2.2=z.2.2 ∧ shot (endData i z).2 (endData i z).1=right i z ∧
    (left i.2 z).1=(rev (right i z)).1 ∧ 0<side (right i z) := by
  let d := charts i.1
  have n : z ∈ d.domain i.2 := h
  have j : endData i z ∈ d.U := d.maps n.2.2.2.1
  have o : datum (endData i z).2.2.2.2 (right i z) = datum z.2.2 (rev (left i.2 z)) :=
    d.right _ n.2.2.2.1
  simp only [datum,rev,Prod.mk.injEq] at o
  obtain ⟨q,g,b,m,k⟩ := o
  have p := d.valid _ j n.2.2.2.2
  exact ⟨n.2.1,⟨_,p⟩,k,p.shot,Prod.ext g.symm
    (Prod.ext b.symm (Prod.ext (by simp [rev,m]) q.symm)),d.sign _ j⟩

theorem read_exact (h : Exact i z) :
    z ∈ roots ↔ left i.2 z=rev (right i z) := by
  obtain ⟨l,r,k,t,e,d⟩ := read h.1
  have n : z ∈ (charts i.1).domain i.2 := h.1
  have y : energy z.2.2 (right i z)=0 := by rw [← t,← k]; exact shot_energy r
  exact h.2.1.trans (scalar_iff (shot_energy l) y e n.2.2.1 d)

theorem read_decode (h : z ∈ domain i) (d : Decodes i z)
    {r : ℝ} {g p q : ℝ → ℝ} (s : System (-1) 1 z.2.2 0 r g p q)
    (v : g 0=z.1) (w : p 0=z.2.1) (l : derivWithin q (Icc 0 r) 0=1) :
    endData i z=(r-i.2,g r,p r,-derivWithin q (Icc 0 r) r,z.2.2) := by
  obtain ⟨j,k,t⟩ := d _ _ _ _ s v w l
  have m := congrArg Prod.fst k
  have n := congrArg Prod.snd k
  exact Prod.ext (by unfold length at j; linarith) (Prod.ext m (Prod.ext n (Prod.ext t (read h).2.2.1)))

theorem exact_match (e : Exact i z) (c : Clear i z)
    (l : B (left i.2 z)=gap (input z)*bend (input z) i.2 ∧
      W (left i.2 z)=gap (input z)*mode (input z) i.2)
    (r : B (right i z)=gap (endData i z).2*terminalB i z ∧
      W (right i z)=gap (endData i z).2*terminalW i z) :
    z ∈ roots ↔ gap (input z)=0 ∨ determinant i z=0 := by
  obtain ⟨a,b,k,t,u,_⟩ := read e.1
  have y : energy z.2.2 (right i z)=0 := by rw [← t,← k]; exact shot_energy b
  have j : B (right i z)*terminalW i z=W (right i z)*terminalB i z := by
    rw [r.1,r.2]
    ring
  rw [read_exact e,← exact_test (l:=left i.2 z) (shot_flow a).1 (shot_energy a) y u c.1 c.2 j,
    l.1,l.2,← mul_eq_zero]
  unfold determinant
  ring_nf

theorem analytic_test (h : z ∈ domain i) (l : affine (input z)) (r : affine (endData i z).2) :
    AnalyticAt ℝ (determinant i) z ∧
    ∀ᶠ a in 𝓝 z, (Exact i a → Clear i a →
      (a ∈ roots ↔ gap (input a)=0 ∨ determinant i a=0)) := by
  obtain ⟨p,q,_⟩ := read h
  have m : AnalyticAt ℝ (fun a => ((i.2:ℝ),input a)) z := by unfold input; fun_prop
  have j : AnalyticAt ℝ (endData i) z :=
    (Reader.regularity (d:=charts i.1) (x:=i.2) (a:=z) h).2.2
  have lb := ((bend_half l (.inr p)).actual p.choose_spec.time).comp (x:=z) (f:=fun a => ((i.2:ℝ),input a)) m
  have lw := ((mode_half l (.inr p)).actual p.choose_spec.time).comp (x:=z) (f:=fun a => ((i.2:ℝ),input a)) m
  have rb := ((bend_half r (.inr q)).actual q.choose_spec.time).comp (x:=z) (f:=endData i) j
  have rw' := ((mode_half r (.inr q)).actual q.choose_spec.time).comp (x:=z) (f:=endData i) j
  refine ⟨(rb.mul lw).add (rw'.mul lb),?_⟩
  filter_upwards [m.continuousAt.eventually (pairs l p),
    j.continuousAt.eventually (pairs r q)] with a u v e c
  rw [(read e.1).2.2.2.1] at v
  exact exact_match e c u v

theorem clear_open (h : z ∈ domain i) (r : affine (endData i z).2) (c : Clear i z) :
    ∀ᶠ a in 𝓝 z, Clear i a := by
  obtain ⟨p,q,_⟩ := read h
  have d := Reader.regularity (d:=charts i.1) (x:=i.2) (a:=z) h
  have l := d.1.continuousAt
  have g : (left i.2 z).1.1≠0 := (shot_flow p).1.1.ne'
  have j : AnalyticAt ℝ (endData i) z := d.2.2
  have f : ContinuousAt (right i) z :=
    (((charts i.1).analytic _ ((charts i.1).maps h.2.2.2.1)).comp (x:=z) (f:=endData i) j).continuousAt
  have b : ContinuousAt (terminalB i) z :=
    (((bend_half r (.inr q)).actual q.choose_spec.time).comp (x:=z) (f:=endData i) j).continuousAt
  have v : ContinuousAt (terminalW i) z :=
    (((mode_half r (.inr q)).actual q.choose_spec.time).comp (x:=z) (f:=endData i) j).continuousAt
  have a : ContinuousAt (fun y => pole (left i.2 y) (rev (right i y))) z := by
    unfold pole rev; fun_prop
  have w : ContinuousAt (fun y => multiplier (left i.2 y) (rev (right i y))
      (terminalB i y) (terminalW i y)) z := by
    unfold multiplier pole rev quadratic adjust
    fun_prop (disch := exact g)
  exact (a.eventually_ne c.1).and (w.eventually_ne c.2)

#print axioms exact_match
#print axioms analytic_test
#print axioms clear_open
end PC3461.Bifurcation
end
