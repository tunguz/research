import Turns.ReversalProjectionMomentsTensor
import Mathlib.Algebra.Polynomial.Reverse

/-!
# Transferring spatial constant terms through reciprocal expansion

At each fixed parameter degree the three phase exponents range over
a finite set. The two expansions of each phase monomial share the same
numerator and denominator in the reciprocal variable. We combine those
fractions before using injectivity. No convergence at infinity is required.
-/

noncomputable section
namespace Turns.Reversal.ProjectionMoments.Reciprocal
open PowerSeries
open scoped Polynomial

variable {R S : Type*} [CommRing R] [CommRing S] (f : R⟦X⟧ →+* S)

def t (u : S) (j : ℤ) : S :=
  u ^ j.toNat * (f X) ^ (-j).toNat * f (omegaSeries R j)

def s (R : Type*) [CommRing R] (j : ℤ) : R⟦X⟧ :=
  omegaSeries R j + 2 * xi R j

abbrev ev (u : S) := Polynomial.eval₂RingHom (f.comp C) u

variable {f} {u : S}

theorem ev_X (f : R⟦X⟧ →+* S) (p : R[X]) : ev f (f X) p = f (p : R⟦X⟧) := by
  have h : ev f (f X) = f.comp Polynomial.coeToPowerSeries.ringHom := by
    ext a
    · change Polynomial.eval₂ _ _ (Polynomial.C a) = f (↑(Polynomial.C a))
      rw [Polynomial.eval₂_C,Polynomial.coe_C,RingHom.comp_apply]
    · change Polynomial.eval₂ _ _ Polynomial.X = f ((Polynomial.X : R[X]) : R⟦X⟧)
      rw [Polynomial.eval₂_X,Polynomial.coe_X]
  rw [h]
  rfl

theorem ev_inj (hf : Function.Injective f) (hu : f X * u = 1) :
    Function.Injective (ev f u) := by
  intro p q hpq
  let : Invertible u := invertibleOfLeftInverse _ _ hu
  have h : ev f u (p-q) = 0 := by rw [map_sub,hpq,sub_self]
  have he := (Polynomial.eval₂_reflect_eq_zero_iff (f.comp C) u _ (p-q) le_rfl).mpr h
  rw [invOf_eq_left_inv hu] at he
  change ev f (f X) _ = 0 at he
  rw [ev_X] at he
  have h₀ := Polynomial.coe_eq_zero_iff.mp (hf (he.trans (map_zero f).symm))
  apply sub_eq_zero.mp
  exact Polynomial.reflect_eq_zero_iff.mp h₀

/-- A common rational expression in the reciprocal variable. -/
def Match (f : R⟦X⟧ →+* S) (u x : S) (z : R⟦X⟧) : Prop :=
  ∃ p d : R[X], IsUnit (d : R⟦X⟧) ∧ ev f u d * x = ev f u p ∧ (d : R⟦X⟧) * z = ↑p

theorem Match.poly (p : R[X]) : Match f u (ev f u p) ↑p :=
  ⟨p, 1, by simp, by simp, by simp⟩

theorem Match.zero : Match f u 0 0 := by
  simpa only [map_zero, Polynomial.coe_zero] using (Match.poly (f:=f) (u:=u) 0)

variable {x x' : S} {z z' : R⟦X⟧}

theorem Match.add (h : Match f u x z) (h' : Match f u x' z') :
    Match f u (x+x') (z+z') := by
  obtain ⟨p,d,hd,hx,hz⟩ := h
  obtain ⟨p',d',hd',hx',hz'⟩ := h'
  refine ⟨p*d'+p'*d, d*d', by rw [Polynomial.coe_mul]; exact hd.mul hd', ?_, ?_⟩
  · simp only [map_add, map_mul, ← hx, ← hx']; ring
  · simp only [Polynomial.coe_add, Polynomial.coe_mul, ← hz, ← hz']; ring

theorem Match.mul (h : Match f u x z) (h' : Match f u x' z') :
    Match f u (x*x') (z*z') := by
  obtain ⟨p,d,hd,hx,hz⟩ := h
  obtain ⟨p',d',hd',hx',hz'⟩ := h'
  refine ⟨p*p', d*d', by rw [Polynomial.coe_mul]; exact hd.mul hd', ?_, ?_⟩
  · rw [map_mul,map_mul,← hx,← hx',mul_mul_mul_comm]
  · rw [Polynomial.coe_mul,Polynomial.coe_mul,← hz,← hz',mul_mul_mul_comm]

theorem Match.transfer (hf : Function.Injective f) (hu : f X * u = 1)
    (h : Match f u x z) (q : R[X]) (hq : x = ev f u q) : z = (q : R⟦X⟧) := by
  obtain ⟨p,d,hd,hx,hz⟩ := h
  rw [hq,← map_mul] at hx
  apply hd.mul_right_inj.mp
  rw [hz,← Polynomial.coe_mul,ev_inj hf hu hx]

theorem axis (hu : f X * u = 1) (j : ℤ) : Match f u (t f u j) (s R j) := by
  let a := (Polynomial.X : R[X])
  have hn (m : ℕ) : ev f u (num m a) = num m u := by
    rw [num_map]
    exact congrArg _ (Polynomial.eval₂_X (f.comp C) u)
  have hc (m : ℕ) : (↑(num m a) : R⟦X⟧) = num m X := by
    change Polynomial.coeToPowerSeries.ringHom _ = _
    rw [num_map]
    exact congrArg _ Polynomial.coe_X
  have ht : Spatial (f X) j (t f u j) := spatial_at_zero f hu j
  cases j with
  | ofNat m =>
    refine ⟨num m a, 1, by simp, ?_, ?_⟩
    · rw [map_one,one_mul,hn]
      apply ((IsUnit.of_mul_eq_one _ hu).pow m).mul_right_inj.mp
      rw [← num_reciprocal hu]
      exact ht
    · rw [Polynomial.coe_one,one_mul,hc,s,signed_eq,
        ite_eq_right (show Int.ofNat m < 0 → False from not_lt_of_ge (Int.natCast_nonneg m))]
      exact omega_nonneg_num m
  | negSucc m =>
    refine ⟨-num m a,(1-a)^(2*m+1),?_,?_,?_⟩
    · simp [a,isUnit_iff_constantCoeff]
    · have e : 1-u = -((1-f X)*u) := by rw [sub_mul,one_mul,hu,neg_sub]
      change (1-f X)^(2*m+1) * t f u (.negSucc m) = f X ^ (m+1) * num m (f X) at ht
      rw [map_pow,map_sub,map_one,show ev f u a = u by exact Polynomial.eval₂_X _ _,
        map_neg,hn,e,(odd_two_mul_add_one m).neg_pow,mul_pow,neg_mul,
        mul_comm ((1-f X)^_),mul_assoc,ht,num_reciprocal hu,← mul_assoc (f X ^ (m+1)),← pow_add,
        show m+1+m = 2*m+1 by omega,← mul_assoc,← mul_pow,mul_comm u,hu,one_pow,one_mul]
    · rw [Polynomial.coe_pow,Polynomial.coe_sub,Polynomial.coe_one,
        show (a : R⟦X⟧) = X by exact Polynomial.coe_X,Polynomial.coe_neg,hc,
        s,signed_eq,ite_eq_left (by omega),mul_neg]
      exact congrArg Neg.neg (omega_neg_num (R:=R) m)

theorem transfer (f : R⟦X⟧ →+* S) (hf : Function.Injective f)
    {u : S} (hu : f X * u = 1) (W : Phases R[X]) (Q : R[X])
    (h : W.coeff.sum (fun e c => c.eval₂ (f.comp C) u *
        t f u e.1 * t f u e.2.1 * t f u e.2.2) = Q.eval₂ (f.comp C) u) :
    W.coeff.sum (fun e c => (c : R⟦X⟧) * s R e.1 * s R e.2.1 * s R e.2.2) = (Q : R⟦X⟧) := by
  refine Match.transfer hf hu ?_ Q h
  unfold Finsupp.sum
  generalize W.coeff.support = I
  induction I using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (Match.zero (f:=f) (u:=u))
  | @insert e I he ih =>
    rw [Finset.sum_insert he,Finset.sum_insert he]
    exact (Match.poly (W.coeff e) |>.mul (axis hu _) |>.mul (axis hu _) |>.mul (axis hu _)).add ih

end Turns.Reversal.ProjectionMoments.Reciprocal
