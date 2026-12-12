import RicciData
import RicciTrace

/- Relating the null-frame calculation to the geometric contraction.
All changes of frame here are at one fixed point. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 500000
noncomputable section
namespace PC3461.Ricci
open AdSGeometry AdSNormal AdSJet LensBoost
attribute [local instance] iF iF' iG iG'
attribute [local instance] i₁ i₁' i₂ i₂'

open Global Values

variable {a : Chart} {x : E} {j : Values} {om : ℝ}

def lifted (j : Values) (om : ℝ) (z : E) := back j.R om z

def axes (j : Values) (om : ℝ) : Fin 5 → E :=
  ![lifted j om T,lifted j om M,lifted j om i,lifted j om e,lifted j om k]

def partners (j : Values) (om : ℝ) : Fin 5 → E :=
  ![j.g⁻¹ • lifted j om M,j.g⁻¹ • lifted j om T,
    j.a⁻¹ • lifted j om i,j.p⁻¹ • lifted j om e,j.b⁻¹ • lifted j om k]

theorem Jets.dual (h : Jets a x j om) :
    Dual (a.g x) (axes j om) (partners j om) := by
  intro u
  apply frame_inj j.R om
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,axes,partners,
    Matrix.cons_val_zero,Matrix.cons_val_succ,frame_add,frame_smul,lifted,h.g,frame_back]
  generalize frame j.R om u = z
  have hg := h.pg
  have ha := h.pa
  have hp := h.pp
  have hb := h.pb
  apply coords <;> simp [metric,entry,base,T,M,i,e,k,v,r,ξ,θ,η] <;> field_simp

theorem Jets.pair (h : Jets a x j om) (z w : E) :
    a.g x z w = (a.g x z (lifted j om T)*a.g x w (lifted j om M) +
      a.g x z (lifted j om M)*a.g x w (lifted j om T))/j.g +
    a.g x z (lifted j om i)*a.g x w (lifted j om i)/j.a +
    a.g x z (lifted j om e)*a.g x w (lifted j om e)/j.p +
    a.g x z (lifted j om k)*a.g x w (lifted j om k)/j.b := by
  simp only [h.g,lifted,frame_back]
  generalize frame j.R om z = y
  generalize frame j.R om w = t
  have hg := h.pg
  have ha := h.pa
  have hp := h.pp
  have hb := h.pb
  simp [metric,entry,base,T,M,i,e,k,v,r,ξ,θ,η]
  field_simp
  ring

variable {S : Tensor4 E} {Γ : E → E → E}

theorem Jets.lowered (h : Jets a x j om) (f : Formula a x S Γ) (l n z : E) :
    a.g x (Γ l n) (lifted j om z) = j.C (frame j.R om l) (frame j.R om n) z := by
  have eq := f.koszul l n (lifted j om z)
  simp only [h.d,lifted,frame_back] at eq
  unfold C lifted
  linarith

theorem Jets.quadratic (h : Jets a x j om) (f : Formula a x S Γ) (l n u w : E) :
    a.g x (Γ l n) (Γ u w) = j.inversePair (frame j.R om l) (frame j.R om n)
      (frame j.R om u) (frame j.R om w) := by
  rw [h.pair]
  simp only [h.lowered f,inversePair]

theorem Jets.riemann (h : Jets a x j om) (f : Formula a x S Γ) (l n u w : E) :
    S l n u w = j.four (frame j.R om l) (frame j.R om n)
      (frame j.R om u) (frame j.R om w) := by
  rw [f.curvature]
  simp only [h.dd,h.quadratic f,four]

theorem Jets.contract (h : Jets a x j om)
    (f : Formula a x (R a x) Γ) (u w : E) :
    contraction a x (axes j om) (partners j om) u w =
      j.trace (frame j.R om u) (frame j.R om w) := by
  simp only [contraction,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,
    axes,partners,Matrix.cons_val_zero,Matrix.cons_val_succ,
    map_smul,LinearMap.smul_apply,smul_eq_mul]
  simp only [h.riemann f,lifted,frame_back,Values.trace]
  ring

theorem Jets.einstein (h : Jets a x j om) (sa : Smooth a x) (n : Nonsingular a x)
    (tr : ∀ u w, j.trace u w = -j.metric u w) : Einstein a x := by
  apply of_frame n h.dual
  intro u w
  rw [h.contract (formula sa n),tr,h.g]

#print axioms Jets.dual
#print axioms Jets.contract
#print axioms Jets.einstein
end PC3461.Ricci
end
