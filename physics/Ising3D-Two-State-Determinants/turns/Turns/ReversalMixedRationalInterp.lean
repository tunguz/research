import Turns.ReversalMixedRaw

/-!
# Interpolation of units on finitely many samples

If a polynomial is a unit at every sample, its reciprocal is polynomial
on that finite set, even over a ring where sample differences need not be
units. Hence pole separation can be used inside the ring of polynomial
functions on the samples.
-/
noncomputable section
namespace Turns.ReversalMixed.Implicit
open Polynomial
variable {R ι : Type*} [CommRing R]

lemma finite_inverse (e : ι → Tri R →+* R) (s : Finset ι) (p : Tri R)
    (hc : ∀ i a, e i (const a) = a) (hu : ∀ i, IsUnit (e i p)) :
    ∃ q : Tri R, ∀ i ∈ s, e i (p*q) = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨q,hq⟩ := ih
    obtain ⟨v,hv⟩ := (hu i).exists_right_inv
    refine ⟨q+(1-p*q)*const v, ?_⟩
    intro j hj
    have eq : p * (q+(1-p*q)*const v) = 1-(1-p*q)*(1-p*const v) := by ring
    rw [eq,map_sub,map_mul,map_sub,map_sub,map_one]
    rcases Finset.mem_insert.mp hj with rfl|h
    · rw [map_mul _ p (const v),hc,hv]; ring
    · rw [hq _ h]; ring

namespace Interp
def sample (s : Set (R × R × R)) : Tri R →+* (s → R) :=
  RingHom.pi fun i => subst i.val.1 i.val.2.1 i.val.2.2

abbrev Image (s : Set (R × R × R)) : Subring (s → R) := RingHom.range (R := Tri R) (sample s)

abbrev reduceAt (s : Set (R × R × R)) : Tri R →+* Image s :=
  RingHom.rangeRestrict (R := Tri R) (sample s)

lemma onto (s : Set (R × R × R)) : Function.Surjective (reduceAt s) :=
  RingHom.rangeRestrict_surjective (R := Tri R) (sample s)

def readAt {s : Set (R × R × R)} (i : s) : Image s →+* R :=
  (Pi.evalRingHom (fun _ : s => R) i).comp (Image s).subtype

theorem readAt_apply {s : Set (R × R × R)} (i : s) (p : Tri R) :
    readAt i ((reduceAt s) p) = subst i.val.1 i.val.2.1 i.val.2.2 p := rfl

theorem readAt_comp {s : Set (R × R × R)} (i : s) :
    (readAt i).comp (reduceAt s) = subst i.val.1 i.val.2.1 i.val.2.2 :=
  RingHom.ext fun _ => rfl

theorem unit {s : Set (R × R × R)} (hs : s.Finite) {p : Tri R}
    (hu : ∀ x y z, (x,y,z) ∈ s → IsUnit (subst x y z p)) :
    IsUnit ((reduceAt s) p) := by
  let _ : Fintype s := hs.fintype
  obtain ⟨q,hq⟩ := finite_inverse (fun i : s => subst i.val.1 i.val.2.1 i.val.2.2)
    Finset.univ p (fun _ _ => subst_const ..) (fun i => hu _ _ _ i.property)
  apply isUnit_of_dvd_one
  refine ⟨(reduceAt s) q, ?_⟩
  rw [← map_mul]
  exact Subtype.ext (funext fun i => (hq i (Finset.mem_univ _)).symm)

end Interp
end Turns.ReversalMixed.Implicit
