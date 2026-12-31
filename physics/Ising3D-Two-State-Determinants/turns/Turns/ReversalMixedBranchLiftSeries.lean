import Mathlib.RingTheory.PowerSeries.Inverse
import Turns.ReversalMixedAxisFixed
import Turns.ReversalMixedBranches

/-!
# Parametrizing an exact candidate by one formal scale

The root k at the regular point 1 is built by the integral contracted
recursion v = 2E - X v², k = 1 + X v. The only inverse needed to lift
the remaining unknowns is that of k, together with the given half.
-/
noncomputable section
namespace Turns.ReversalMixed.BranchLift
open PowerSeries
variable {R : Type*} [CommRing R]

theorem root (E : R) :
    ∃ k : R⟦X⟧, constantCoeff k = 1 ∧ 2*(X*C E) = k*(k-1) := by
  obtain ⟨v,hv,_⟩ := Axis.solve_scalar (fun v : R⟦X⟧ => 2*C E-X*(v*v))
    (fun _ _ _ h => (h.mul h).step _)
  refine ⟨1+X*v,by simp,?_⟩
  linear_combination -X*hv

theorem formal (j : Bool) (E r : R) (h₂ : IsUnit (2 : R)) :
    ∃ (B P Q k h : R⟦X⟧), Candidate j k (C r*X) P Q B ∧
      2*(X*C E) = k*(k-1) ∧ 2*h = 1 ∧ constantCoeff k = 1 := by
  obtain ⟨k,hk,he⟩ := root E
  have hu : IsUnit k := isUnit_iff_constantCoeff.mpr (hk.symm ▸ isUnit_one)
  obtain ⟨v,hv⟩ := hu.exists_right_inv
  obtain ⟨w,hw⟩ := (show IsUnit (2:R⟦X⟧) by simpa only [map_ofNat] using h₂.map (C (R:=R))).exists_right_inv
  refine ⟨w*(if j then 3*k-1 else 2-3*k),v*(2*(1-k*(C r*X))),
    v*((if j then 1 else -2)+k*(C r*X)),k,w,⟨?_,?_,?_⟩,he,hw,hk⟩ <;>
    rw [← mul_assoc] <;> simp [hv,hw]

theorem specialize {j : Bool} {k P Q B : R⟦X⟧} {r : R}
    (ev : R⟦X⟧ →+* R) (hC : ∀ x, ev (C x) = x)
    (h : Candidate j k (C r*X) P Q B) :
    Candidate j (ev k) (ev X*r) (ev P) (ev Q) (ev B) := by
  have h₁ := congrArg ev h.p
  have h₂ := congrArg ev h.q
  have h₃ := congrArg ev h.b
  simp only [map_mul,map_add,map_sub,map_neg,map_one,map_ofNat,apply_ite ev,
    hC, mul_comm r (ev X)] at h₁ h₂ h₃
  exact ⟨h₁,h₂,h₃⟩

theorem root_specialize {F : Type*} [Field F] (φ : R →+* F)
    (units : ∀ x, φ x ≠ 0 → IsUnit x) (ev : R⟦X⟧ →+* R) (hC : ∀ x, ev (C x) = x)
    (ht : φ (ev X) = 0) {u E : R} (hu : φ u = 1) (hu' : 2*(ev X*E) = u*(u-1))
    {k : R⟦X⟧} (hk : constantCoeff k = 1) (he : 2*(X*C E) = k*(k-1)) : ev k = u := by
  have hk' : φ (ev k) = 1 := by
    obtain ⟨a,ha⟩ := PowerSeries.X_dvd_iff.mpr (show constantCoeff (k-1) = 0 by simp [hk])
    have hh := congrArg (φ.comp ev) ha
    simp only [RingHom.comp_apply,map_sub,map_one,map_mul,ht,zero_mul,sub_eq_zero] at hh
    exact hh
  have ha : IsUnit (ev k+u-1) := units _ (by rw [map_sub,map_add,hk',hu,map_one]; simp)
  have hb := congrArg ev he
  simp only [map_mul,hC,map_ofNat,map_sub,map_one] at hb
  apply ha.mul_left_cancel
  linear_combination hu' - hb

theorem unique {j : Bool} {u r P Q B p q b : R} (hu : IsUnit u) (h₂ : IsUnit (2:R))
    (h : Candidate j u r P Q B) (h' : Candidate j u r p q b) :
    B = b ∧ P = p ∧ Q = q :=
  ⟨h₂.mul_left_cancel (h.b.trans h'.b.symm), hu.mul_left_cancel (h.p.trans h'.p.symm),
    hu.mul_left_cancel (h.q.trans h'.q.symm)⟩

end Turns.ReversalMixed.BranchLift
