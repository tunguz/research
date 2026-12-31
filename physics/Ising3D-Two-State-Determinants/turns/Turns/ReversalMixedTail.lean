import Turns.ReversalMixedScaleEnd
import Turns.ReversalDecayLeading

/-!
# Dividing a projected tail by the cubic scale

Every projected coefficient is bounded by one. Strictly smaller
weighted terms can have arbitrary and nonuniform valuation gaps.
A single finite partial sum at the requested precision suffices.
-/
noncomputable section
namespace Turns.ReversalMixed
open Reversal.Poles Filter Topology IsUltrametricDist

variable {K ι : Type*} [NormedField K] [IsUltrametricDist K]

theorem leading_error {w f : ι → K} {a : ι} {s : K}
    (ha : w a ≠ 0) (hf : ∀ i, ‖f i‖ ≤ 1)
    (hu : ∀ i, i ≠ a → ‖w a‖ ≤ ‖w i‖ → f i = 0)
    (hs : HasSum (fun i => w i * f i) s) :
    ‖s - w a*f a‖ < ‖w a‖ := by
  classical
  have hp := norm_pos_iff.mpr ha
  have ht : Tendsto (fun t : Finset ι => ∑ i ∈ t, w i * f i) atTop (𝓝 s) := hs
  obtain ⟨t,ht,ha'⟩ := ((Metric.tendsto_nhds.mp ht _ hp).and
    (eventually_ge_atTop ({a} : Finset ι))).exists
  rw [dist_comm,dist_eq_norm] at ht
  have bound (u : Finset ι) (h : a ∉ u) : ‖∑ i ∈ u, w i*f i‖ < ‖w a‖ := by
    induction u using Finset.induction_on with
    | empty => simpa using hp
    | @insert i u hi ih =>
      simp only [Finset.mem_insert,not_or] at h
      rw [Finset.sum_insert hi]
      apply (norm_add_le_max _ _).trans_lt
      refine max_lt ?_ (ih h.2)
      by_cases e : ‖w a‖ ≤ ‖w i‖
      · rw [hu i (Ne.symm h.1) e,mul_zero,norm_zero]
        exact hp
      exact (norm_mul _ _).le.trans_lt
        ((mul_le_of_le_one_right (norm_nonneg _) (hf i)).trans_lt (lt_of_not_ge e))
  have hb := bound (t.erase a) (by simp)
  rw [Finset.sum_erase_eq_sub (ha' (Finset.mem_singleton_self a))] at hb
  simpa only [sub_add_sub_cancel] using (norm_add_le_max _ _).trans_lt (max_lt ht hb)

theorem integral_tail {w : ι → K} {f : ι → integers K} {a : ι} {p u : integers K}
    (hp : (p:K) ≠ 0) (ha : w a = (p:K)^3)
    (hu : ∀ i, i ≠ a → ‖w a‖ ≤ ‖w i‖ → f i = 0)
    (hs : HasSum (fun i => w i * (f i : K)) (-((p:K)^2 * u))) :
    ∃ v : integers K, u+p*v = 0 ∧ residue v = residue (f a) := by
  let s := -((p:K)^2 * u)
  let v := s / w a
  have hn : w a ≠ 0 := by rw [ha]; exact pow_ne_zero _ hp
  have he := leading_error (f := fun i => (f i : K)) hn
    (fun i => (f i).property) (fun i hi h => by rw [hu i hi h]; rfl) hs
  have hv : ‖v - (f a:K)‖ < 1 := by
    have h : v - (f a:K) = (s - w a*f a)/w a := by unfold v; field_simp
    rw [h,norm_div,div_lt_one (norm_pos_iff.mpr hn)]
    exact he
  have hv' : ‖v‖ ≤ 1 := by
    have e := (norm_add_le_max _ _).trans (max_le hv.le (f a).property)
    simpa only [sub_add_cancel] using e
  refine ⟨⟨v,hv'⟩,?_,?_⟩
  · apply (integers K).subtype_injective
    change (u:K) + (p:K)*v = 0
    unfold v s
    rw [ha]
    field_simp
    ring
  · rw [← sub_eq_zero,← map_sub,valnorm_lt]
    exact hv

end Turns.ReversalMixed
