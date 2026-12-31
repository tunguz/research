import Turns.ReversalMixedSamples

/-!
# Interpolation of the moving principal coefficient

On finitely many points in the residue disk, the unit denominator of the
moving coefficient has a common polynomial inverse. Including the origin
preserves its exact constant specialization. The numerator already vanishes
to order three on the auxiliary slice.
-/

noncomputable section
namespace Turns.ReversalMixed.Implicit

open Polynomial

variable {R k : Type*} [CommRing R] [Field k] [CharP k 3] {φ : R →+* k}

private theorem interpolate_inverse (p : R[X]) (s : Finset R)
    (hu : ∀ z ∈ s, IsUnit (p.eval z)) :
    ∃ q : R[X], ∀ z ∈ s, p.eval z * q.eval z = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨q,hq⟩ := ih (fun z hz => hu z (Finset.mem_insert_of_mem hz))
    obtain ⟨v,hv⟩ := (hu a (Finset.mem_insert_self ..)).exists_right_inv
    refine ⟨q + (1-p*q)*C v, ?_⟩
    intro z hz
    rw [eval_add,eval_mul,eval_C,eval_sub,eval_one,eval_mul]
    rcases Finset.mem_insert.mp hz with rfl | h
    · linear_combination (1-p.eval z*q.eval z)*hv
    · rw [hq z h, sub_self,zero_mul,add_zero,hq z h]

private theorem interpolate_dden {s : Set (Triple R)} (hs : s.Finite)
    (hz : ∀ x y z, (x,y,z) ∈ s → φ x=0 ∧ φ y=0 ∧ φ z=0)
    (hu : ∀ a, φ a ≠ 0 → IsUnit a) :
    ∃ q : R[X], dden (1:R) * q.eval 0 = 1 ∧
      ∀ x y z, (x,y,z) ∈ s → dden (1+z) * q.eval z = 1 := by
  classical
  have ht := (hs.image (fun u ↦ u.2.2)).insert 0
  have hunit : ∀ z ∈ ht.toFinset, IsUnit (eval z (dden (1+X : R[X]))) := by
    intro z hz'
    have rz : φ z = 0 := by
      rcases ht.mem_toFinset.mp hz' with rfl | ⟨⟨x,y,z'⟩,h,rfl⟩
      · exact map_zero _
      · exact (hz x y z' h).2.2
    apply hu
    simpa [dden,rz] using (dden_one (k := k))
  obtain ⟨q,hq⟩ := interpolate_inverse _ _ hunit
  refine ⟨q, ?_, ?_⟩
  · simpa [dden] using hq 0 (ht.mem_toFinset.mpr (Set.mem_insert ..))
  · intro x y z h
    simpa [dden] using hq z (ht.mem_toFinset.mpr
      (Set.mem_insert_of_mem 0 ⟨(x,y,z),h,rfl⟩))

theorem interpolate_moving (I : Ideal R) {s : Set (Triple R)} (hs : s.Finite)
    (hz : ∀ x y z, (x,y,z) ∈ s → φ x=0 ∧ φ y=0 ∧ φ z=0)
    (hu : ∀ a, φ a ≠ 0 → IsUnit a)
    {f : R → R → R → R}
    (hf : ∀ x y z, φ z = 0 → dden (1+z)*f x y z = dnum (1+z) (2+y) (1+x)) :
    ∃ d, Approx I s f d ∧ dden (1:k[X][X]) * pin φ d = dnum 1 (2+X) (1+C X) ∧
    X^3 ∣ dden (1+X:k[X]) * value (red φ d) seed 0 - dnum (1+X) 2 (1+seed) := by
  obtain ⟨q,h₀,hq⟩ := interpolate_dden hs hz hu
  let n : Tri R := dnum (1+C (C X)) (2+X) (1+C X)
  refine ⟨C (C q)*n, ?_, ?_, ?_⟩
  · intro x y z h
    have hn : subst x y z n = dnum (1+z) (2+y) (1+x) := by
      simp [n,dnum,subst]
    rw [map_mul,hn, ← hf x y z (hz x y z h).2.2,
      show subst x y z (C (C q)) = q.eval z by simp [subst],
      ← mul_assoc,mul_comm (q.eval z),hq x y z h,one_mul,sub_self]
    exact I.zero_mem
  · have hn : pin φ n = dnum 1 (2+X) (1+C X) := by
      simp [n,dnum,pin,red]
    have hq' : dden (1:k[X][X]) * pin φ (C (C q)) = 1 := by
      simpa [pin,red,dden,← coeff_zero_eq_eval_zero] using
        congrArg (fun a => (C (C (φ a)) : k[X][X])) h₀
    rw [map_mul,hn,← mul_assoc,hq',one_mul]
  · have hn : value (red φ (C (C q)*n)) seed 0 =
        q.map φ * dnum (1+X:k[X]) 2 (1+seed) := by
      simp [n,dnum,red,value]
    rw [hn]
    have hx : X^3 ∣ dnum (1+X:k[X]) 2 (1+seed) := dseed
    exact dvd_sub (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hx _) _) hx

end Turns.ReversalMixed.Implicit
