import BifurcationJets

/- An exact determinant test at a short section before the right
axis. The coefficients clearing the apparent poles have nonzero
limits, so the test loses no matching equation. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 250000
noncomputable section
namespace PC3461.Bifurcation
open AdSResponse AdSSection Match Negative
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod

def pole (l r : S) := l.1.2.2.1 - l.2.1 - l.2.2 - r.2.2
def adjust (l r : S) := 2*l.1.2.2.1-l.2.1-r.2.1-r.2.2
def quadratic (l r : S) := l.1.2.2.2*(2*l.1.2.1/l.1.1-4+2*l.1.1) +
  l.2.1^2+l.2.1*r.2.1+r.2.1^2-3*l.1.2.2.1*(l.2.1+r.2.1)+2*l.1.2.2.1^2
def multiplier (l r : S) (b w : ℝ) :=
  b*(pole l r*quadratic l r - l.1.2.2.2*(l.1.2.1/l.1.1)*adjust l r) +
    w*pole l r*l.1.2.2.2*l.1.1*(l.2.1+r.2.1-l.1.2.2.1)

variable {l r : S} {K b w : ℝ}

theorem B_rev (l : S) : B (rev l) = B l := by
  simp only [B,A,rev]
  ring

theorem W_rev (l : S) : W (rev l) = -W l := by
  unfold W
  rw [B_rev]
  simp only [rev,A]
  ring

theorem pole_equation (a : energy K l=0) (d : energy K r=0) (i : l.1=r.1) :
    pole l r*(l.2.2-r.2.2) + adjust l r*(l.2.1-r.2.1)=0 := by
  simp only [energy,i] at a d
  simp only [pole,adjust,i]
  linear_combination a-d

theorem B_sub (a : regular l) (i : l.1=r.1) :
    l.1.2.2.2^2*(B l-B r)=l.1.1*(l.2.1+r.2.1-l.1.2.2.1)*(l.2.1-r.2.1) := by
  have p := a.2.2
  simp only [B,A,← i]
  field_simp
  ring

theorem W_sub (a : regular l) (i : l.1=r.1) :
    l.1.2.2.2^3*(W l-W r)=l.1.2.2.2*(l.1.2.1/l.1.1)*(l.2.2-r.2.2) +
      quadratic l r*(l.2.1-r.2.1) := by
  obtain ⟨g,_,q⟩ := a
  simp only [W,B,A,quadratic,← i]
  field_simp
  ring

theorem cleared (j : regular l) (a : energy K l=0) (d : energy K r=0) (i : l.1=r.1) :
    pole l r*l.1.2.2.2^3*(b*(W l-W r)+w*(B l-B r)) =
      multiplier l r b w*(l.2.1-r.2.1) := by
  unfold multiplier
  linear_combination b*pole l r*(W_sub j i) + w*pole l r*l.1.2.2.2*(B_sub j i) +
    b*l.1.2.2.2*(l.1.2.1/l.1.1)*(pole_equation a d i)

theorem rev_energy (r : S) (K : ℝ) : energy K (rev r)=energy K r := by
  simp only [energy,rev]
  ring

theorem exact_test (j : regular l) (a : energy K l=0) (d : energy K r=0)
    (i : l.1=(rev r).1) (p : pole l (rev r)≠0) (m : multiplier l (rev r) b w≠0)
    (u : B r*w=W r*b) :
    b*W l+w*B l=0 ↔ l=rev r := by
  constructor
  · intro z
    have e := (rev_energy r K).trans d
    have v : b*(W l-W (rev r))+w*(B l-B (rev r))=0 := by
      rw [W_rev,B_rev]
      linear_combination z-u
    have t := cleared (b:=b) (w:=w) j a e i
    rw [v,mul_zero,eq_comm] at t
    have q := (mul_eq_zero.mp t).resolve_left m
    have k := pole_equation a e i
    rw [q,mul_zero,add_zero] at k
    exact Prod.ext i (Prod.ext (sub_eq_zero.mp q)
      (sub_eq_zero.mp ((mul_eq_zero.mp k).resolve_left p)))
  intro h
  rw [h,W_rev,B_rev]
  linear_combination u

theorem clear_near {a : Data} (h : positive a) (n : b≠0) (w : ℝ) :
    ∀ᶠ z : S × S × ℝ × ℝ in 𝓝 (rev (axis a),axis a,b,w),
      pole z.1 (rev z.2.1)≠0 ∧ multiplier z.1 (rev z.2.1) z.2.2.1 z.2.2.2≠0 := by
  let x := (rev (axis a),axis a,b,w)
  have g : x.1.1.1≠0 := h.1.ne'
  have p : ContinuousAt (fun z : S × S × ℝ × ℝ => pole z.1 (rev z.2.1)) x := by
    unfold pole rev
    fun_prop
  have c : ContinuousAt (fun z : S × S × ℝ × ℝ =>
      multiplier z.1 (rev z.2.1) z.2.2.1 z.2.2.2) x := by
    unfold multiplier pole quadratic adjust rev
    fun_prop (disch := exact g)
  have k := h.2.2.ne'
  exact (p.eventually_ne (by simp [x,axis,rev,pole,k])).and
    (c.eventually_ne (by simp [x,axis,rev,multiplier,pole,quadratic,n,k]))

#print axioms exact_test
#print axioms clear_near
end PC3461.Bifurcation
end
