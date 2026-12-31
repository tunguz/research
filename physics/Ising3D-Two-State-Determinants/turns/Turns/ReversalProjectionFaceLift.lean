import Turns.ReversalProjectionLeading
import Turns.ReversalProjectionMomentsSector

/-!
# Saturation commutes with the extra parameter grading

After applying a face test to a homogeneous phase coefficient, every term
with positive extra grading vanishes. This identifies the leading faces
of the full graded determinant with those of the fixed-phase model.
-/
noncomputable section
namespace Turns.Projection.Jet.Face
open PowerSeries Turns.Reversal.ProjectionMoments

variable {R k : Type*} [CommRing R] [CommRing k] (m : Face) (ψ : R →+* k)

theorem le_cost {n : ℕ} {e : Exponents} (h : m.pick n e) : n ≤ cost e := by
  unfold cost
  cases m <;> simp only [pick] at h <;> omega

theorem sat_zero {n i : ℕ} {g : Phases R} (hg : Bounded g n) (hi : n < i) :
    m.project ψ i g = 0 := by
  change g.coeff.sum (fun e x => if m.pick i e then ψ x else 0) = 0
  exact Finset.sum_eq_zero fun e he => ite_eq_right
    (fun p => (not_le.mpr hi) ((m.le_cost p).trans (hg e he)))

theorem base_lift (f : Phases R⟦X⟧) (n : ℕ) :
    m.project ψ n (coeff 0 (Pole.lift R f)) =
      m.project (ψ.comp constantCoeff) n f := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | single e a =>
    have he : coeff 0 (Pole.lift R (AddMonoidAlgebra.single e a)) =
        AddMonoidAlgebra.single e (constantCoeff a) := by
      ext x
      rw [Pole.coeff_lift, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
        Finsupp.single_apply, Finsupp.single_apply]
      split <;> simp
    rw [he,single,single,RingHom.comp_apply]

theorem push_zero_lift {f : Phases R⟦X⟧} (hf : Bounded f 0) :
    m.push ψ (Pole.φ R f) = m.push (ψ.comp constantCoeff) (Input.zeroTerm f) := by
  rw [Pole.φ,RingHom.comp_apply,push_C,push_zeroTerm]
  congr 1
  ext1 n
  rw [lower_coeff,coeff_C]
  split
  · subst n; exact m.base_lift ψ f 0
  · exact m.sat_zero ψ (Pole.lift_bounded hf n) (by omega)

theorem push_once_lift {f : Phases R⟦X⟧} (hf : Bounded f 1) :
    m.push ψ (Pole.φ R f * C X) = m.push (ψ.comp constantCoeff) (Input.firstTerm f) := by
  rw [Pole.φ,RingHom.comp_apply,← map_mul C,push_C,push_firstTerm]
  congr 1
  ext1 n
  cases n with
  | zero => rw [lower_coeff]; simp
  | succ n =>
    rw [lower_coeff,coeff_succ_mul_X,coeff_succ_mul_X,coeff_C]
    split
    · subst n; exact m.base_lift ψ f 1
    · exact m.sat_zero ψ (Pole.lift_bounded hf n) (by omega)

open Input.Formula
variable (A : Input R⟦X⟧)

theorem lift_L (i : Fin 3) :
    m.push ψ (L A (Pole.φ R) X i) = m.push (ψ.comp constantCoeff) (A.L i) := by
  have hb := Pole.bounded_sub (cc (A.ρ * A.M^2)) ((cc A.M).mul (A.w_bound i))
  rw [L,Input.L,map_add,map_add,push_one,push_one,m.push_mul ψ good_X (Pole.zero_good hb),
    m.push_mul _ good_X (Input.zeroTerm_bound hb),push_X,push_X,m.push_zero_lift ψ hb]

theorem lift_H (i : Fin 3) :
    m.push ψ (H A (Pole.φ R) X (C X) i) = m.push (ψ.comp constantCoeff) (A.H i) := by
  have hb := Pole.bounded_sub ((cc (A.p + 2*A.ρ*A.E)).mul (A.S_bound i))
    ((cc (2*A.p)).mono (Nat.zero_le 1))
  rw [H,Input.H,map_add,map_add,m.lift_L ψ A,m.push_mul ψ good_X (Pole.once_good hb),
    m.push_mul _ good_X (Input.firstTerm_bound hb),push_X,push_X,m.push_once_lift ψ hb]

theorem lift_F (i : Fin 3) :
    m.push ψ (F A (Pole.φ R) X (C X) i) = m.push (ψ.comp constantCoeff) (A.F i) := by
  have hc := ((cc A.B).mul (A.w_bound i)).add (cc A.ℓ)
  have hb := Pole.bounded_sub ((cc (A.p + A.q + A.ρ*A.E)).mul (A.S_bound i))
    ((cc (2*A.p+2*A.q)).mono (Nat.zero_le 1))
  rw [F,Input.F,map_add (m.push ψ),map_add (m.push ψ),map_add (m.push (ψ.comp constantCoeff)),map_add (m.push (ψ.comp constantCoeff)),m.lift_L ψ A,m.push_mul ψ good_X (Pole.once_good hb),
    m.push_mul _ good_X (Input.firstTerm_bound hb),m.push_mul ψ good_X (Pole.zero_good hc),
    m.push_mul _ good_X (Input.zeroTerm_bound hc),push_X,push_X,m.push_once_lift ψ hb,
    m.push_zero_lift ψ hc]

theorem lift_delta (i j l : Fin 3) :
    m.push ψ (delta A (Pole.φ R) X (C X) i j l) =
      m.push (ψ.comp constantCoeff) (A.delta i j l) := by
  have h₁ := (Pole.H_good A i).sub (Pole.F_good A i)
  have h₂ := (A.H_good i).sub (A.F_good i)
  have hb := (cc (A.E*(1-A.a₀)^2)).mul (A.pair_bound i j)
  rw [delta,Input.delta,map_sub,map_sub,
    m.push_mul ψ (h₁.mul (Pole.F_good A j)) (Pole.F_good A l),
    m.push_mul _ (h₂.mul (A.F_good j)) (A.F_good l),
    m.push_mul ψ h₁ (Pole.F_good A j),m.push_mul _ h₂ (A.F_good j),
    m.push_mul ψ (Pole.pair_good A i j) (Pole.F_good A l),
    m.push_mul _ ((good_X.pow 2).mul (Input.firstTerm_bound hb)) (A.F_good l),
    pairTerm,m.push_mul ψ (good_X.pow 2) (Pole.once_good hb),
    m.push_mul _ (good_X.pow 2) (Input.firstTerm_bound hb)]
  simp only [map_sub,lift_F,lift_H,m.push_once_lift ψ hb,push_pow _ _ good_X,push_X]

theorem lift_graded :
    m.push ψ (Pole.graded A) = m.push (ψ.comp constantCoeff) A.quotient := by
  simp only [Pole.graded,value,Input.quotient,map_add,m.lift_delta ψ A]
  rw [m.push_mul ψ ((Pole.F_good A 0).mul (Pole.F_good A 1)) (Pole.F_good A 2),
    m.push_mul _ ((A.F_good 0).mul (A.F_good 1)) (A.F_good 2),
    m.push_mul ψ (Pole.F_good A 0) (Pole.F_good A 1),
    m.push_mul _ (A.F_good 0) (A.F_good 1)]
  simp only [lift_F]

theorem lift_log [Algebra ℚ R] [Algebra ℚ k] :
    m.push ψ (logOf (Pole.graded A)) =
      m.push (ψ.comp constantCoeff) (logOf A.quotient) := by
  rw [m.push_log ψ (Pole.graded_good A) (Pole.graded_constant A),lift_graded,
    m.push_log _ A.quotient_good A.quotient_constant]

end Turns.Projection.Jet.Face
