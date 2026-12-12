import AdSResolution
import NegativeClassification

/- Ordinary volume-coordinate evolution in the interior. The state is
(G,P,Q',Q,U,V), with U=Q G'/G and V=Q P'/P. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 500000
noncomputable section
namespace PC3461.Match
open AdSResponse AdSSection
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod

abbrev S := Data × ℝ × ℝ
abbrev Param := ℝ × S

def regular (z : S) := 0<z.1.1 ∧ 0<z.1.2.1 ∧ 0<z.1.2.2.2

def vector (K : ℝ) (z : S) : S :=
  let ((g,p,r,q),u,v) := z
  ((g*u/q,p*v/q,-2+6*g,r),p/g-2+2*g,K/(g*p^2)-p/g+2*g)

def Flow (K : ℝ) (w : ℝ → S) (x : ℝ) :=
  regular (w x) ∧ HasDerivAt w (vector K (w x)) x

def axis (a : Data) : S := ((a.1,a.2.1,a.2.2.1,0),0,0)

def positive (a : Data) := 0<a.1 ∧ 0<a.2.1 ∧ 0<a.2.2.1

/-- The point x is regular and can be reached from an analytic axis
with the specified inward slope. No second endpoint is required. -/
structure Launch (a : Data) (w : ℝ → S) (x : ℝ) : Prop where
  time : 0 < x
  pos : positive a
  start : w 0 = axis a
  germ : AnalyticAt ℝ w 0
  slope : HasDerivAt (fun y => (w y).1.2.2.2) a.2.2.1 0
  flow : ∀ t ∈ Ioc 0 x, Flow a.2.2.2 w t

variable {z : S} {K t : ℝ} {w v : ℝ → S}

theorem opened : IsOpen {z | regular z} := by
  unfold regular
  exact (isOpen_lt (f:=fun _ : S => (0:ℝ)) (g:=fun y => y.1.1) continuous_const (by fun_prop)).inter
    ((isOpen_lt (f:=fun _ : S => (0:ℝ)) (g:=fun y => y.1.2.1) continuous_const (by fun_prop)).inter
      (isOpen_lt (f:=fun _ : S => (0:ℝ)) (g:=fun y => y.1.2.2.2) continuous_const (by fun_prop)))

theorem positive_open : IsOpen {a | positive a} := by
  unfold positive
  exact (isOpen_lt (f:=fun _ : Data => (0:ℝ)) (g:=fun y => y.1) continuous_const (by fun_prop)).inter
    ((isOpen_lt (f:=fun _ : Data => (0:ℝ)) (g:=fun y => y.2.1) continuous_const (by fun_prop)).inter
      (isOpen_lt (f:=fun _ : Data => (0:ℝ)) (g:=fun y => y.2.2.1) continuous_const (by fun_prop)))

theorem analytic_vector (K : ℝ) (hz : regular z) : AnalyticAt ℝ (vector K) z := by
  obtain ⟨h,p,q⟩ := hz
  unfold vector
  fun_prop (disch := positivity)

theorem flow_unique (e : w t = v t) (d : ∀ᶠ x in 𝓝 t, Flow K w x)
    (b : ∀ᶠ x in 𝓝 t, Flow K v x) : w =ᶠ[𝓝 t] v := by
  have r := analytic_vector K d.self_of_nhds.1
  obtain ⟨L,U,hU,lip⟩ := (r.contDiffAt (n:=1)).exists_lipschitzOnWith
  refine ODE_solution_unique_of_eventually (v := fun _ => vector K) (s := fun _ => U)
    (K := L) (Eventually.of_forall (fun _ => lip)) ?_ ?_ e
  · exact (d.mono fun _ h => h.2).and (d.self_of_nhds.2.continuousAt hU)
  exact (b.mono fun _ h => h.2).and
    (b.self_of_nhds.2.continuousAt (show U ∈ 𝓝 (v t) by rwa [← e]))

theorem local_solution (K : ℝ) (hz : regular z) :
    ∃ w : ℝ → S, w 0=z ∧ ∀ᶠ t in 𝓝 (0:ℝ), Flow K w t := by
  obtain ⟨f,b⟩ := ((analytic_vector K hz).contDiffAt (n:=1)).exists_eventually_eq_hasDerivAt 0
  rw [← nhds_prod_eq] at b
  have c : Tendsto (fun t : ℝ => (z,t)) (𝓝 0) (𝓝 (z,0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have d := c.eventually b
  have h : f z 0=z := d.self_of_nhds.1
  have r : regular (f z 0) := h.symm ▸ hz
  exact ⟨f z,h,(d.self_of_nhds.2.continuousAt.eventually (opened.eventually_mem r)).and
    (d.mono fun _ j => j.2)⟩

#print axioms analytic_vector
#print axioms flow_unique
#print axioms local_solution
end PC3461.Match
end
