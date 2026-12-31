import Turns.ReversalRepeatDegreeTensor

/-!
# Recovering the unnormalized determinant at repeated coordinates

The outer power series variable is ρ and the inner one counts bonds.
No residue-field specialization takes place in the identities below.
-/
noncomputable section
namespace Turns.RepeatDegree
open PowerSeries

variable {R S V : Type*} [CommRing R] [CommRing S] [CommRing V]

private theorem rem_eq_aux (x z y g : R) (hy : y = 1+x-z) (hg : y*g=(1-x)^2) :
    (1+x-z)*(y-(1-x)-(1-x)+g) = (z-2*x)^2 := by
  subst y
  linear_combination hg

theorem rem_eq (j : Fin 3) :
    (1+(X : Three R)^2 - ax j Z)*remAxis j = (ax j Z - 2*X^2)^2 := by
  have hs : Y*(Y-(1-X^2)-(1-X^2)+G : AxisSeries R) = (Z - 2*X^2)^2 := by
    have h := rem_eq_aux (X^2) Z Y G Y_eq (Y_mul_G (R := R))
    rw [← Y_eq] at h
    exact h
  have he := congrArg (ax j) hs
  rw [map_mul, map_pow, map_sub, map_mul, map_ofNat, map_pow, ax_x] at he
  have hy := congrArg (ax j) (Y_eq (R := R))
  rw [map_sub, map_add, map_one, map_pow, ax_x] at hy
  rw [← hy]
  exact he

def lift (R : Type*) [CommRing R] : R →+* (Three R)⟦X⟧ :=
  C.comp (scalar R)

def pz (j : Fin 3) : (Three R)⟦X⟧ := C (ax j Z)

def pr (j : Fin 3) : (Three R)⟦X⟧ := C (remAxis j)

def px : (Three R)⟦X⟧ := C (X^2)

theorem rem_lift (j : Fin 3) :
    (1+(px : (Three R)⟦X⟧)-pz j)*pr j = (pz j-2*px)^2 := by
  have h := congrArg C (rem_eq (R := R) j)
  rw [map_mul, map_sub, map_add, map_one, map_pow C (_ - _), map_sub, map_mul, map_ofNat] at h
  exact h

private theorem map_term (s : R →+* S) (c : S →+* V) (a b d e f : R) (x z r : S) (ρ : V) :
    Algebraic.term (c (s a)) (c (s b)) (c (s d)) (c (s e)) (c (s f)) ρ (c x) (c z) (c r) =
    1 + c (s a*z + s b*x + s d*r)*ρ^1 + c (s e*x + s f*r)*ρ^2 := by
  simp only [Algebraic.term, map_add, map_mul, pow_one]

theorem F_eq (u b d e g i : R) (j : Fin 3) :
    Algebraic.F (lift R u) (lift R b) (lift R d) (lift R e) (lift R g) (lift R i) X
      px (pz j) (pr j) = fFactor u b d e g i j := by
  have he := map_term (S := Three R) (V := (Three R)⟦X⟧) (scalar R) (C (R := Three R)) (b-u) (2*(u-d)-2*g+2*i) (d-u+g) (u^2) (e-u*b)
    (X^2) (ax j Z) (remAxis j) X
  change Algebraic.term (lift R (b-u)) (lift R (2*(u-d)-2*g+2*i)) (lift R (d-u+g))
    (lift R (u^2)) (lift R (e-u*b)) X px (pz j) (pr j) = fFactor u b d e g i j at he
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat] at he
  exact he

theorem H_eq (u d e : R) (j : Fin 3) :
    Algebraic.H (lift R u) (lift R d) (lift R e) X px (pz j) (pr j) = hFactor u d e j := by
  have he := map_term (S := Three R) (V := (Three R)⟦X⟧) (scalar R) (C (R := Three R)) (-u) (2*(u-d)) (d-u) (u^2) (2*e)
    (X^2) (ax j Z) (remAxis j) X
  change Algebraic.term (lift R (-u)) (lift R (2*(u-d))) (lift R (d-u))
    (lift R (u^2)) (lift R (2*e)) X px (pz j) (pr j) = hFactor u d e j at he
  simp only [map_sub, map_mul, map_pow, map_ofNat, map_neg] at he
  exact he

theorem pair_eq (j k : Fin 3) :
    Algebraic.crossTerm (px : (Three R)⟦X⟧) (pz j) (pz k) (pr j) (pr k) = C (pair j k) := by
  have hy (a : Fin 3) : (ax a Y : Three R) = 1+X^2-ax a Z := by
    rw [Y_eq, map_sub, map_add, map_one, map_pow, ax_x]
  simp only [pair, hy, Algebraic.crossTerm, pr, px, pz, map_ofNat, map_sub, map_add, map_mul, map_one]

theorem cross_eq (e : R) (j k : Fin 3) :
    lift R e * X^2 * Algebraic.crossTerm px (pz j) (pz k) (pr j) (pr k) = cross e j k := by
  rw [pair_eq, cross, map_mul]
  change C (scalar R e) * X^2 * C (pair j k) = C (scalar R e) * C (pair j k) * X^2
  exact mul_right_comm (C (scalar R e) : (Three R)⟦X⟧) (X^2) (C (pair j k))

theorem total_eq (u b d e g i : R) :
    Algebraic.total (lift R u) (lift R b) (lift R d) (lift R e) (lift R g) (lift R i)
      X px pz pr = tensor u b d e g i := by
  simp only [Algebraic.total, F_eq, H_eq, cross_eq, tensor, assemble]

def rawTensor (u b d e g i h : R) :=
  ReversalTensor.invariantTensor
    (Algebraic.scaled (lift R u) (lift R b) (lift R d) (lift R e) (lift R g) (lift R i)
      (lift R h) X) px pz

theorem raw_eq (u b d e g i h : R) (hh : 2*h=1) :
    rawTensor u b d e g i h =
    (1+px-pz 0)*(1+px-pz 1)*(1+px-pz 2)*tensor u b d e g i := by
  have hh' := congrArg (lift R) hh
  rw [map_mul, map_ofNat, map_one] at hh'
  rw [rawTensor, Algebraic.split _ _ _ _ _ _ _ _ _ _ pr hh' rem_lift, total_eq]

end Turns.RepeatDegree
