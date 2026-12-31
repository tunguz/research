import Turns.ReversalStraightResonance

/-!
# Extracting the marked face by a second weight variable

Insert Z in τ, B and q, and Z² in D, e, V and every marked L.
The numerator of the normalized determinant minus one carries Z²
per marked axis. This file computes that coefficient in every power
of the logarithm. The marked straight factors L and M are arbitrary,
so the identities retain their exponents separately.
-/
noncomputable section
namespace Turns.Reversal.Straight.Tensor.Resonance
variable {R S : Type*} [CommRing R] [CommRing S]

theorem jump_ray (i : Axis R) : jump i * ray i = jump i := by
  cases i <;> simp [jump,ray]

theorem jump_c (x e L : R) (i : Axis R) :
    c x e (.pass L) i = e*x*jump i ∧ c x e i (.pass L) = e*x*jump i := by
  cases i <;> simp [c,jump]

theorem tri_first (h₀ h₁ h₂ u₀ u₁ u₂ c₀₁ c₁₂ c₂₀ Z : R) :
    tri (Z*h₀) h₁ h₂ (Z*u₀) u₁ u₂ (Z*c₀₁) c₁₂ (Z*c₂₀) =
      Z * tri h₀ h₁ h₂ u₀ u₁ u₂ c₀₁ c₁₂ c₂₀ := by
  unfold tri; ring

theorem tri_pair (h₀ h₁ h₂ u₀ u₁ u₂ Z : R) :
    tri (Z*h₀) (Z*h₁) h₂ (Z*u₀) (Z*u₁) u₂ 0 0 0 =
      Z^2 * tri h₀ h₁ h₂ u₀ u₁ u₂ 0 0 0 := by
  unfold tri; ring

def numerator (Z τ L V B : R) := B*(τ-Z*L) + V*(1-Z*τ)

theorem h_mark (Z τ L D : R) :
    h (1-Z*τ) (Z^2*D) (.pass (Z^2*L)) = Z^2*(L+D*(1-Z*τ)) := by
  unfold h; ring

theorem u_mark (Z τ L V B q : R) :
    u (1-Z*τ) (Z^2*V) (Z*B) (Z*q) (.pass (Z^2*L)) = Z^2*numerator Z τ L V B := by
  unfold u numerator; ring

theorem c_mark (Z τ L e : R) (i : Axis R) :
    c (1-Z*τ) (Z^2*e) (.pass (Z^2*L)) i = Z^2*(e*(1-Z*τ)*jump i) ∧
    c (1-Z*τ) (Z^2*e) i (.pass (Z^2*L)) = Z^2*(e*(1-Z*τ)*jump i) := by
  rw [(jump_c _ _ _ _).1,(jump_c _ _ _ _).2]
  constructor <;> ring

theorem c_zero (x : R) (i j : Axis R) : c x 0 i j = 0 := by
  cases i <;> cases j <;> simp [c]

def rawOne (Z τ L D e V B q : R) (i j : Axis R) :=
  det (1-Z*τ) (Z^2*D) (Z^2*e) (Z^2*V) (Z*B) (Z*q) (.pass (Z^2*L)) i j -
    (Z^2*L)*ray i*ray j

def reducedOne (Z τ L D e V B q : R) (i j : Axis R) :=
  let x := 1-Z*τ
  tri (L+D*x) (h x (Z^2*D) i) (h x (Z^2*D) j)
    (numerator Z τ L V B) (u x (Z^2*V) (Z*B) (Z*q) i) (u x (Z^2*V) (Z*B) (Z*q) j)
    (e*x*jump i) (c x (Z^2*e) i j) (e*x*jump j) -
    L*ray i*ray j

theorem rawOne_eq (Z τ L D e V B q : R) (i j : Axis R) :
    rawOne Z τ L D e V B q i j = Z^2*reducedOne Z τ L D e V B q i j := by
  rw [rawOne,det,h_mark,u_mark,(c_mark _ _ _ _ _).1,(c_mark _ _ _ _ _).2,tri_first]
  simp only [reducedOne,mul_sub,mul_assoc]

def rawTwo (Z τ L M V B q : R) (i : Axis R) :=
  det (1-Z*τ) 0 0 (Z^2*V) (Z*B) (Z*q) (.pass (Z^2*L)) (.pass (Z^2*M)) i -
    (Z^2*L)*(Z^2*M)*ray i

def reducedTwo (Z τ L M V B q : R) (i : Axis R) :=
  let x := 1-Z*τ
  tri L M (h x 0 i) (numerator Z τ L V B) (numerator Z τ M V B)
    (u x (Z^2*V) (Z*B) (Z*q) i) 0 0 0 -
    L*M*ray i

theorem rawTwo_eq (Z τ L M V B q : R) (i : Axis R) :
    rawTwo Z τ L M V B q i = Z^4*reducedTwo Z τ L M V B q i := by
  have hh (L : R) : h (1-Z*τ) 0 (.pass (Z^2*L)) = Z^2*L := by simp [h]
  rw [rawTwo,det,hh,hh,u_mark,u_mark,c_zero,c_zero,c_zero,tri_pair]
  simp only [reducedTwo,← pow_mul]
  ring

open PowerSeries

def lift (i : Axis R) : Axis R⟦X⟧ :=
  match i with
  | .pass L => .pass (C L)
  | .act z => .act (C z)

theorem ray_lift (i : Axis R) : constantCoeff (ray (lift i)) = ray i := by
  cases i <;> simp [lift,ray]

theorem jump_lift (i : Axis R) : constantCoeff (jump (lift i)) = jump i := by
  cases i <;> simp [lift,jump]

theorem h_lift (x D : R⟦X⟧) (hD : constantCoeff D = 0) (i : Axis R) :
    constantCoeff (h x D (lift i)) = ray i := by cases i <;> simp [lift,h,ray,hD]

theorem u_lift (x V B q : R⟦X⟧) (hV : constantCoeff V = 0)
    (hB : constantCoeff B = 0) (hq : constantCoeff q = 0) (i : Axis R) :
    constantCoeff (u x V B q (lift i)) = 0 := by
  cases i <;> simp [lift,u,hV,hB,hq]

theorem c_lift (x e : R⟦X⟧) (he : constantCoeff e = 0) (i j : Axis R) :
    constantCoeff (c x e (lift i) (lift j)) = 0 := by
  cases i <;> cases j <;> simp [lift,c,he]

theorem lead_one (τ L D e V B q : R) (i j : Axis R) :
    constantCoeff (reducedOne X (C τ) (C L) (C D) (C e) (C V) (C B) (C q) (lift i) (lift j)) =
      (D+e*(jump i+jump j))*ray i*ray j := by
  have hh (i : Axis R) := h_lift (1-X*C τ) (X^2*C D) (by simp) i
  have hu (i : Axis R) := u_lift (1-X*C τ) (X^2*C V) (X*C B) (X*C q)
    (by simp) (by simp) (by simp) i
  have hc := c_lift (1-X*C τ) (X^2*C e) (by simp) i j
  simp only [reducedOne,tri,map_add,map_mul,map_sub,map_one,map_ofNat,constantCoeff_X,
    constantCoeff_C,ray_lift,jump_lift,hh,hu,hc]
  linear_combination -e*ray j*jump_ray i - e*ray i*jump_ray j

theorem lead_two (τ L M V B q : R) (i : Axis R) :
    constantCoeff (reducedTwo X (C τ) (C L) (C M) (C V) (C B) (C q) (lift i)) =
      -(V+B*τ)^2*ray i := by
  have hh := h_lift (1-X*C τ) 0 (by simp) i
  have hu := u_lift (1-X*C τ) (X^2*C V) (X*C B) (X*C q)
    (by simp) (by simp) (by simp) i
  simp only [reducedTwo,tri,numerator,map_add,map_mul,map_sub,map_one,map_zero,map_ofNat,
    constantCoeff_X,constantCoeff_C,ray_lift,hh,hu]
  ring

theorem coeff_power (a : R⟦X⟧) (r j : ℕ) :
    coeff (r*j) ((X^r*a)^j) = (constantCoeff a)^j := by
  rw [mul_pow,← pow_mul,coeff_X_pow_mul',ite_eq_left (le_refl _),Nat.sub_self,
    coeff_zero_eq_constantCoeff_apply,map_pow]

theorem power_one (τ L D e V B q : R) (i j : Axis R) (n : ℕ) :
    coeff (2*n) ((rawOne X (C τ) (C L) (C D) (C e) (C V) (C B) (C q) (lift i) (lift j))^n) =
      ((D+e*(jump i+jump j))*ray i*ray j)^n := by
  rw [rawOne_eq,coeff_power,lead_one]

theorem power_two (τ L M V B q : R) (i : Axis R) (n : ℕ) :
    coeff (4*n) ((rawTwo X (C τ) (C L) (C M) (C V) (C B) (C q) (lift i))^n) =
      (-(V+B*τ)^2*ray i)^n := by
  rw [rawTwo_eq,coeff_power,lead_two]

end Turns.Reversal.Straight.Tensor.Resonance
