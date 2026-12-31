import Turns.ReversalStraightAssembly
import Mathlib.RingTheory.PowerSeries.Expand

/-!
# Euler identities on the exposed face

Cyclic and ordinary differentiation are not interchangeable after
reduction. This argument projects the characteristic-zero coefficient
recursion before reducing. On this face the total degree constraint
makes every coefficient sum finite.
-/
noncomputable section
namespace Turns.Reversal.Straight.Infinity

open Finset PowerSeries Poles

variable {A : Type*} [CommRing A]

def mon (u v r : A) (d : Exp) : Polynomial A :=
  Polynomial.C (u^(d 0) * v^(d 2) * r^(d 5)) * Polynomial.X^(d 1)

theorem mon_add (u v r : A) (d e : Exp) :
    mon u v r (d+e) = mon u v r d * mon u v r e := by
  simp only [mon,Pi.add_apply,pow_add,map_mul]; ring

theorem top_add {i j : ℕ} {d e : Exp} (hd : d ∈ top i) (he : e ∈ top j) :
    d+e ∈ top (i+j) := by
  simp only [mem_top,main,aux,Pi.add_apply] at hd he ⊢
  omega

abbrev Rows (A : Type*) := ℕ → Exp → A

def face (u v r : A) (G : Rows A) (n : ℕ) :=
  ∑ d ∈ top n, Polynomial.C (G n d) * mon u v r d

def conv (G F : Rows A) (i j : ℕ) (d : Exp) :=
  ∑ a ∈ top i, ∑ b ∈ top j, if d = a+b then G i a * F j b else 0

theorem face_conv (u v r : A) (G F : Rows A) (i j : ℕ) :
    (∑ d ∈ top (i+j), Polynomial.C (conv G F i j d)*mon u v r d) =
      face u v r G i * face u v r F j := by
  simp only [conv,face,map_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun a ha => ?_
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun b hb => ?_
  rw [sum_eq_single_of_mem (a+b) (top_add ha hb)]
  · rw [ite_eq_left rfl,mon_add,map_mul]; ring
  · intro d _ hd
    rw [ite_eq_right hd,map_zero,zero_mul]

def Recursion (G F : Rows A) :=
  ∀ n, ∀ d ∈ top n, (2*n:A) * G n d =
    6 * ∑ ij ∈ antidiagonal n, conv G F ij.1 ij.2 d

def bonds (u v r : A) (G : Rows A) : (Polynomial A)⟦X⟧ :=
  PowerSeries.expand 2 (by decide) (PowerSeries.mk (face u v r G))

variable {G F : Rows A}

set_option maxHeartbeats 600000 in
theorem Recursion.eq (h : Recursion G F) (u v r : A) :
    (6*bonds u v r F) * bonds u v r G = X * derivative (bonds u v r G) := by
  refine PowerSeries.ext fun m => ?_
  rw [Ising3D.coeff_X_mul_derivative,mul_assoc,mul_comm (bonds u v r F),
    coeff_ofNat_mul,bonds,bonds,← map_mul]
  by_cases hm : 2 ∣ m
  · obtain ⟨n,rfl⟩ := hm
    rw [coeff_expand_mul,coeff_expand_mul,coeff_mk,coeff_mul]
    simp only [coeff_mk]
    conv_rhs =>
      unfold face
      rw [mul_sum]
    have e (d : Exp) (hd : d ∈ top n) :
        ((↑(2*n : ℕ) : Polynomial A) * (Polynomial.C (G n d) * mon u v r d)) =
          6 * ∑ ij ∈ antidiagonal n,
            Polynomial.C (conv G F ij.1 ij.2 d) * mon u v r d := by
      have hh := congrArg Polynomial.C (h n d hd)
      simp only [map_mul,map_natCast,map_ofNat,map_sum] at hh
      rw [← sum_mul, ← mul_assoc (6 : Polynomial A), ← hh]
      simp [mul_assoc]
    rw [sum_congr rfl e,← mul_sum,sum_comm (s := top n)]
    apply congrArg (fun z : Polynomial A => 6*z)
    apply sum_congr rfl
    intro ij hij
    have hi := mem_antidiagonal.mp hij
    rw [← hi]
    exact (face_conv u v r G F ij.1 ij.2).symm
  · rw [coeff_expand_of_not_dvd _ _ _ hm,coeff_expand_of_not_dvd _ _ _ hm,mul_zero,mul_zero]

theorem Recursion.formal (h : Recursion G F) (u v r : A)
    (hu : constantCoeff (bonds u v r G) = 1) (n : ℕ) :
    6 * face u v r F n = coeff (2*n) (Boundary.euler (bonds u v r G)) := by
  rw [Boundary.euler_eq hu (h.eq u v r),coeff_ofNat_mul,bonds,coeff_expand_mul,coeff_mk]

end Turns.Reversal.Straight.Infinity

