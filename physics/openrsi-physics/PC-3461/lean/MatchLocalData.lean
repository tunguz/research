import MatchCountable

/- For a complete trajectory seen near a regular right axis, control the
unknown remaining length and unknown axis data directly by the measured
state. The slope, logarithms and both fluxes are in the inward direction. -/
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
abbrev R (w : ℝ → S) (x : ℝ) := (w x).1.2.2.1
abbrev U (w : ℝ → S) (x : ℝ) := (w x).2.1
abbrev V (w : ℝ → S) (x : ℝ) := (w x).2.2
abbrev D (w : ℝ → S) (x : ℝ) := U w x + V w x
abbrev L (w : ℝ → S) (x : ℝ) := P w x / G w x
abbrev J (K : ℝ) (w : ℝ → S) (x : ℝ) := K / (G w x * P w x ^ 2)
abbrev root (w : ℝ → S) (x : ℝ) := Real.sqrt (Q w x)

def Small (c K : ℝ) (z : S) :=
  c < z.1.2.2.1 ∧
  100*|z.2.1| < c ∧ 100*|z.2.1+z.2.2| < c ∧
  100*Real.sqrt z.1.2.2.2 < c ∧
  100*(Real.sqrt z.1.2.2.2 * (z.1.2.1/z.1.1)) < c ∧
  100*(Real.sqrt z.1.2.2.2 * (K/(z.1.1*z.1.2.1^2))) < c

structure Tail (a : Data) (w : ℝ → S) (x : ℝ) : Prop extends Launch a w x where
  twist : 0<a.2.2.2
  bound : ∀ t ∈ Ioc 0 x, G w t<1

structure Short (a : Data) (w : ℝ → S) (x c : ℝ) : Prop extends Tail a w x where
  coef : 0<c
  small : Small c a.2.2.2 (w x)

variable {a : Data} {w : ℝ → S} {x c t : ℝ} {f g : ℝ → ℝ}
local notation "A" => Icc (0:ℝ) x
local notation "B" => Ioo (0:ℝ) x

theorem mono (h : ContinuousOn f A)
    (d : ∀ t ∈ B, ∃ z, HasDerivAt f z t ∧ 0 ≤ z) : MonotoneOn f A := by
  intro u hu v hv l
  rcases l.eq_or_lt with rfl|l
  · exact le_rfl
  have k (t : ℝ) (ht : t ∈ Ioo u v) := d t ⟨hu.1.trans_lt ht.1,ht.2.trans_le hv.2⟩
  choose m b using k
  have j (t : ℝ) (ht : t ∈ Ioo u v) : HasDerivAt f (deriv f t) t :=
    (b _ ht).1.differentiableAt.hasDerivAt
  obtain ⟨t,ht,e⟩ := exists_hasDerivAt_eq_slope f (deriv f) l
    (h.mono (Icc_subset_Icc hu.1 hv.2)) j
  rw [(b t ht).1.deriv] at e
  apply sub_nonneg.mp
  rw [← (eq_div_iff (sub_ne_zero.mpr l.ne')).mp e]
  exact mul_nonneg (b t ht).2 (sub_nonneg.mpr l.le)

theorem comparison (hf : ContinuousOn f A) (hg : ContinuousOn g A)
    (d : ∀ t ∈ B, ∃ u v, HasDerivAt f u t ∧ HasDerivAt g v t ∧ |u| ≤ v)
    {s t : ℝ} (hs : s ∈ A) (ht : t ∈ A) (l : s ≤ t) :
    |f t-f s| ≤ g t-g s := by
  have pl : MonotoneOn (fun t => g t+f t) A := by
    apply mono (hg.add hf)
    intro t m
    obtain ⟨u,v,p,q,e⟩ := d t m
    exact ⟨_,q.fun_add p,by linarith [(abs_le.mp e).1]⟩
  have mi : MonotoneOn (fun t => g t-f t) A := by
    apply mono (hg.sub hf)
    intro t m
    obtain ⟨u,v,p,q,e⟩ := d t m
    exact ⟨_,q.fun_sub p,by linarith [(abs_le.mp e).2]⟩
  rw [abs_le]
  constructor <;> linarith [pl hs ht l,mi hs ht l]

namespace Tail
variable (h : Tail a w x)
include h

theorem pg (ht : t ∈ A) : 0<G w t := by
  rcases ht.1.eq_or_lt with rfl|u
  · simp only [G,h.start,axis]; exact h.pos.1
  exact (h.flow _ ⟨u,ht.2⟩).1.1

theorem pp (ht : t ∈ A) : 0<P w t := by
  rcases ht.1.eq_or_lt with rfl|u
  · simp only [P,h.start,axis]; exact h.pos.2.1
  exact (h.flow _ ⟨u,ht.2⟩).1.2.1

theorem area (ht : t ∈ A) : 0 ≤ Q w t := by
  rcases ht.1.eq_or_lt with rfl|u
  · simp [Q,h.start,axis]
  exact (h.flow _ ⟨u,ht.2⟩).1.2.2.le

theorem dR (ht : t ∈ Ioc 0 x) : HasDerivAt (R w) (-2+6*G w t) t :=
  d₁ (d₂ (d₂ (d₁ (h.flow t ht).2)))

theorem dU (ht : t ∈ Ioc 0 x) : HasDerivAt (U w) (L w t-2+2*G w t) t :=
  d₁ (d₂ (h.flow t ht).2)

theorem dD (ht : t ∈ Ioc 0 x) :
    HasDerivAt (D w) (J a.2.2.2 w t - 2+4*G w t) t := by
  refine ((h.dU ht).fun_add (d₂ (d₂ (h.flow t ht).2))).congr_deriv ?_
  simp only [vector,J,G,L,P]
  ring

theorem dRoot (ht : t ∈ Ioc 0 x) :
    HasDerivAt (root w) (R w t/(2*root w t)) t :=
  (h.flow _ ht).R.sqrt (h.flow _ ht).1.2.2.ne'

theorem cR : ContinuousOn (R w) A := h.limit.fst.snd.snd.fst
theorem cQ : ContinuousOn (Q w) A := h.limit.fst.snd.snd.snd
theorem cG : ContinuousOn (G w) A := h.limit.fst.fst
theorem cP : ContinuousOn (P w) A := h.limit.fst.snd.fst
theorem cU : ContinuousOn (U w) A := h.limit.snd.fst
theorem cD : ContinuousOn (D w) A := h.cU.add h.limit.snd.snd
theorem cRoot : ContinuousOn (root w) A := h.cQ.sqrt

theorem slope_bound (ht : t ∈ A) : |R w x-R w t| ≤ 4*(x-t) := by
  rw [mul_sub]
  refine comparison (g:=fun s => 4*s) h.cR (by fun_prop) ?_ ht
    (right_mem_Icc.mpr h.time.le) ht.2
  intro y hy
  have j : y ∈ Ioc 0 x := ⟨hy.1,hy.2.le⟩
  refine ⟨_,4,h.dR j,by simpa using (hasDerivAt_id' y).const_mul 4,?_⟩
  rw [abs_le]
  constructor <;> linarith [h.bound y j,h.pg (Ioo_subset_Icc_self hy)]

end Tail
#print axioms Tail.slope_bound
#print axioms Tail.dD
end Local
end PC3461.Match
end
