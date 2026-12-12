import MatchUnique

/- Conservation and the scalar equality test. The energy here is Q times
the usual constraint. The signed quantity R-U-V distinguishes the two
roots of the quadratic without ever dividing by a small value of Q. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 500000
noncomputable section
namespace PC3461.Match
open AdSResponse AdSSection
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod

def energy (K : ℝ) (z : S) : ℝ :=
  let ((g,p,r,q),u,v) := z
  r*(2*u+v) - (u^2+u*v+v^2) - q*(6*g + p/g - 4 + K/(g*p^2))

def side (z : S) : ℝ := z.1.2.2.1 - (z.2.1 + z.2.2)
def difference (z : S) : ℝ := z.2.2-z.2.1
def rev (z : S) : S :=
  ((z.1.1,z.1.2.1,-z.1.2.2.1,z.1.2.2.2),-z.2.1,-z.2.2)

variable {K t x : ℝ} {a : Data} {w : ℝ → S} {z l r : S}

theorem Flow.derivative (h : Flow K w t) : HasDerivAt (energy K ∘ w) 0 t := by
  have g := d₁ (d₁ h.2)
  have p := d₁ (d₂ (d₁ h.2))
  have b := d₁ (d₂ (d₂ (d₁ h.2)))
  have q := d₂ (d₂ (d₂ (d₁ h.2)))
  have u := d₁ (d₂ h.2)
  have v := d₂ (d₂ h.2)
  obtain ⟨hg,hp,hq⟩ := h.1
  have c := (((g.const_mul 6).add (p.fun_div g hg.ne')).sub_const 4).add
    ((hasDerivAt_const t K).fun_div (g.fun_mul (p.fun_pow 2)) (by positivity))
  have m := (b.fun_mul ((u.const_mul 2).add v)).sub
    (((u.fun_pow 2).add (u.fun_mul v)).add (v.fun_pow 2))
  apply (m.sub (q.fun_mul c)).congr_deriv
  simp only [vector,Pi.add_apply]
  field_simp
  ring

theorem Launch.energy (h : Launch a w x) : Match.energy a.2.2.2 (w x)=0 := by
  have m : ContinuousOn (Match.energy a.2.2.2 ∘ w) (Icc 0 x) := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl|i
    · have pg : 0 < (w 0).1.1 := by rw [h.start]; exact h.pos.1
      have pp : 0 < (w 0).1.2.1 := by rw [h.start]; exact h.pos.2.1
      have d := h.germ.continuousAt
      apply ContinuousAt.continuousWithinAt
      unfold Function.comp Match.energy
      fun_prop (disch := positivity)
    exact (h.flow t ⟨i,ht.2⟩).derivative.continuousAt.continuousWithinAt
  obtain ⟨t,_,d⟩ := exists_hasDerivAt_eq_slope _ (fun _ => 0) h.time m
    (fun y hy => (h.flow y ⟨hy.1,hy.2.le⟩).derivative)
  have e : Match.energy a.2.2.2 (w 0) = 0 := by simp [h.start,Match.energy,axis]
  simpa only [Function.comp_apply,e,sub_zero,zero_mul] using (eq_div_iff
    (sub_ne_zero.mpr h.time.ne')).mp d |>.symm

theorem scalar_iff (hl : energy K l=0) (hr : energy K r=0) (e : l.1=(rev r).1)
    (sl : side l<0) (sr : 0<side r) :
    difference l + difference r=0 ↔ l=rev r := by
  refine ⟨fun j => ?_,fun d => by rw [d]; unfold difference rev; simp⟩
  have a := congrArg Prod.fst e
  have b := congrArg (fun z => z.2.1) e
  have c := congrArg (fun z => z.2.2.1) e
  have d := congrArg (fun z => z.2.2.2) e
  simp only [rev] at a b c d
  simp only [difference] at j
  have m : 3 * (l.2.1+r.2.1) * (side l - side r) = 0 := by
    simp only [energy,a,b,c,d] at hl hr
    simp only [side,c]
    linear_combination 2*hl - 2*hr +
      (2*r.1.2.2.1 + 2*l.2.2 - r.2.1 - 2*r.2.2 + l.2.1)*j
  have n := (mul_eq_zero.mp m).resolve_right (sub_ne_zero.mpr (sl.trans sr).ne)
  exact Prod.ext e (Prod.ext (show l.2.1= -r.2.1 by linarith) (show l.2.2= -r.2.2 by linarith))

#print axioms Launch.energy
#print axioms scalar_iff
end PC3461.Match
end
