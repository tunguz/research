import Turns.ReversalRepeatDegreeSeries

/-!
# The repeated-root degree bound for the normalized tensor

In the outer variable we grade u,b,d,g,i by one and e by two.
The inner variable t counts bonds. Y and G are the two one-axis
generators with product (1-t²)². The strict specialization is d=u,
e=g=i=0, before passage to the residue field.
-/

noncomputable section
namespace Turns.RepeatDegree

open Axis PowerSeries

variable {R : Type*} [CommRing R]

def remAxis (j : Fin 3) : Three R := ax j (Y - (1-X^2) - (1-X^2) + G)

def first (a b c : R) (j : Fin 3) : Three R :=
  scalar R a * ax j Z + scalar R b * X^2 + scalar R c * remAxis j

def second (a b : R) (j : Fin 3) : Three R :=
  scalar R a * X^2 + scalar R b * remAxis j

def factor (a b c d e : R) (j : Fin 3) : (Three R)⟦X⟧ :=
  1 + C (first a b c j) * X^1 + C (second d e j) * X^2

def fFactor (u b d e g i : R) :=
  factor (b-u) (2*(u-d)-2*g+2*i) (d-u+g) (u^2) (e-u*b)

def hFactor (u d e : R) :=
  factor (-u) (2*(u-d)) (d-u) (u^2) (2*e)

def pair (j k : Fin 3) : Three R :=
  ax j Y * remAxis k + ax k Y * remAxis j -
    scalar R 2 * ((ax j Z - scalar R 2 * X^2) * (ax k Z - scalar R 2 * X^2))

def cross (e : R) (j k : Fin 3) : (Three R)⟦X⟧ :=
  C (scalar R e * pair j k) * X^2

def assemble (F H : Fin 3 → (Three R)⟦X⟧) (e : R) : (Three R)⟦X⟧ :=
  F 0 * F 1 * F 2 +
  ((H 0 - F 0) * F 1 * F 2 + (H 1 - F 1) * F 2 * F 0 + (H 2 - F 2) * F 0 * F 1) -
  (cross e 0 1 * F 2 + cross e 1 2 * F 0 + cross e 2 0 * F 1)

def tensor (u b d e g i : R) : (Three R)⟦X⟧ :=
  assemble (fFactor u b d e g i) (hFactor u d e) e

private theorem loose_scalar {m : ℕ} {f : Three R} (a : R) (h : Loose m f) :
    Loose m (scalar R a * f) := by
  have hp := (Loose.const a).mul h
  rwa [zero_add] at hp

private theorem first_loose (a b c : R) (j : Fin 3) :
    Loose 1 (first a b c j) :=
  .add (.add (loose_scalar _ (.z _)) (loose_scalar _ .x)) (loose_scalar _ (.r _))

private theorem first_strict (a : R) (j : Fin 3) :
    Valid true 1 (first a 0 0 j) := by
  rw [first, map_zero, zero_mul, zero_mul, add_zero, add_zero]
  exact (Valid.const a).mul (.z j)

private theorem second_loose (a b : R) (j : Fin 3) :
    Loose 1 (second a b j) :=
  .add (loose_scalar _ .x) (loose_scalar _ (.r _))

private theorem pair_loose (j k : Fin 3) :
    Loose 2 (pair j k : Three R) :=
  .sub (.add (.mul (ax_word j .Y_one) (.r k)) (.mul (ax_word k .Y_one) (.r j)))
    (loose_scalar _ (.mul (.sub (.z _) (loose_scalar _ .x)) (.sub (.z _) (loose_scalar _ .x))))

private theorem factor_valid {s : Bool} (a b c d e : R) (j : Fin 3)
    (h : Valid s 1 (first a b c j)) :
    (validTest s).ok (factor a b c d e j) :=
  .add (.add .one (.term h)) (.term (Valid.low (second_loose d e j) (by decide) (fun _ => by decide)))

private theorem assemble_valid {s : Bool} {F H : Fin 3 → (Three R)⟦X⟧} {e : R}
    (hf : ∀ j, (validTest s).ok (F j)) (hh : ∀ j, (validTest s).ok (H j))
    (hc : ∀ j k, (validTest s).ok (cross e j k)) : (validTest s).ok (assemble F H e) := by
  have h (a b c : Fin 3) := (((hh a).sub (hf a)).mul (hf b)).mul (hf c)
  exact ((((hf 0).mul (hf 1)).mul (hf 2)).add
    (((h 0 1 2).add (h 1 2 0)).add (h 2 0 1))).sub
    ((((hc 0 1).mul (hf 2)).add ((hc 1 2).mul (hf 0))).add ((hc 2 0).mul (hf 1)))

theorem tensor_ok (u b d e g i : R) : (validTest false).ok (tensor u b d e g i) := by
  apply assemble_valid
  · exact fun j => factor_valid _ _ _ _ _ j (Valid.base (first_loose _ _ _ _))
  · exact fun j => factor_valid _ _ _ _ _ j (Valid.base (first_loose _ _ _ _))
  · exact fun j k => .term (Valid.base (loose_scalar e (pair_loose j k)))

theorem tensor_strict_ok (u b : R) : (validTest true).ok (tensor u b u 0 0 0) := by
  apply assemble_valid
  · intro j
    rw [fFactor, sub_self, mul_zero, sub_zero, add_zero]
    exact factor_valid _ _ _ _ _ j (first_strict _ _)
  · intro j
    rw [hFactor, sub_self, mul_zero]
    exact factor_valid _ _ _ _ _ j (first_strict _ _)
  · intro j k
    have ht : Valid true 2 (scalar R 0 * pair j k) := by
      rw [map_zero, zero_mul]; exact Valid.zero
    exact .term ht

theorem tensor_constant (u b d e g i : R) :
    constantCoeff (tensor u b d e g i) = 1 := by
  have hf (a b c d e : R) (j : Fin 3) : constantCoeff (factor a b c d e j) = 1 := by
    simp only [factor, map_add, map_mul, map_one, map_pow, constantCoeff_X,
      pow_one, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
  have hc (j k : Fin 3) : constantCoeff (cross e j k) = 0 := by
    rw [cross, map_mul, map_pow, constantCoeff_X, zero_pow (by decide), mul_zero]
  simp only [tensor, assemble, map_sub, map_add, map_mul, fFactor, hFactor, hf, hc,
    sub_self, zero_mul, one_mul, add_zero]
  exact sub_zero (1 : Three R)

variable [Algebra ℚ R]

theorem log_bound (u b d e g i : R) {m n : ℕ} (h : m < n) :
    coeff (2*n) (ct3 (coeff m (logOf (tensor u b d e g i)))) = 0 := by
  have ht : Projected false m (coeff m (projectSeries (logOf (tensor u b d e g i)))) :=
    log_ok (tensor_ok u b d e g i) (tensor_constant _ _ _ _ _ _) m
  rw [projectSeries, coeff_mk] at ht
  exact ht.1 _ (by omega)

theorem norm_bound (u b d e g i : R) {m n : ℕ} (h : m < n) :
    coeff (2*n) (coeff m (normSeries (tensor u b d e g i))) = 0 := by
  have ht : Projected false m (coeff m (normSeries (tensor u b d e g i))) :=
    norm_ok (tensor_ok u b d e g i) (tensor_constant _ _ _ _ _ _) m
  exact ht.1 _ (by omega)

theorem norm_strict (u b : R) {n : ℕ} (h : 0 < n) :
    coeff (2*n) (coeff n (normSeries (tensor u b u 0 0 0))) = 0 := by
  have ht : Projected true n (coeff n (normSeries (tensor u b u 0 0 0))) :=
    norm_ok (tensor_strict_ok u b) (tensor_constant _ _ _ _ _ _) n
  exact ht.2 rfl h

end Turns.RepeatDegree
