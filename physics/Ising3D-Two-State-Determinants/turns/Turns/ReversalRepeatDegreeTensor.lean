import Turns.ReversalRepeatDegree
import Turns.ReversalWalkTensor

/-!
# Identifying the normalized repeated-root tensor

This file proves the polynomial identity before taking logarithms.
The inverse-axis input is used only via the relation Y G = (1-X)².
-/

noncomputable section
namespace Turns.RepeatDegree

open PowerSeries

variable {R : Type*} [CommRing R]

namespace Algebraic

def params (u b d e g i h : R) : Fin 9 → R :=
  let a := 1+u
  let c := u-1
  let f := c^2*h
  ![a,b,c,d,e,f,g,1-d-f+a*c,i]

theorem alpha (u b d e g i h : R) :
    ReversalTensor.alpha (params u b d e g i h) = 2 := by
  simp [ReversalTensor.alpha, params]
  ring

theorem beta (u b d e g i h : R) :
    ReversalTensor.beta (params u b d e g i h) = 1 := by
  simp [ReversalTensor.beta, params]

def term (a b c d e ρ x z r : R) :=
  1 + (a*z + b*x + c*r)*ρ + (d*x + e*r)*ρ^2

def F (u b d e g i ρ x z r : R) :=
  term (b-u) (2*(u-d)-2*g+2*i) (d-u+g) (u^2) (e-u*b) ρ x z r

def H (u d e ρ x z r : R) :=
  term (-u) (2*(u-d)) (d-u) (u^2) (2*e) ρ x z r

def scaled (u b d e g i h ρ : R) := params (u*ρ) (b*ρ) (d*ρ) (e*ρ^2) (g*ρ) (i*ρ) h

private theorem F_base (u b d e g i x z r h : R)
    (hh : 2*h = 1) (hr : (1+x-z)*r = (z-2*x)^2) :
    ReversalTensor.F (params u b d e g i h) x z = (1+x-z)*F u b d e g i 1 x z r := by
  simp only [ReversalTensor.F, ReversalTensor.xi, alpha, beta]
  simp [params, ReversalTensor.diff, ReversalTensor.factor, F, term]
  linear_combination (u-1)^2 * (x + x^2 - x*z) * hh - (d-u+e-u*b+g)*hr

private theorem H_base (u b d e g i x z r h : R)
    (hh : 2*h = 1) (hr : (1+x-z)*r = (z-2*x)^2) :
    ReversalTensor.H (params u b d e g i h) x z = (1+x-z)*H u d e 1 x z r := by
  simp only [ReversalTensor.H, alpha, beta]
  simp [params, ReversalTensor.factor, ReversalTensor.omega, H, term]
  linear_combination (u-1)^2 * (x + x^2 - x*z) * hh - (d-u+2*e)*hr

theorem scaled_F (u b d e g i h ρ x z r : R)
    (hh : 2*h = 1) (hr : (1+x-z)*r = (z-2*x)^2) :
    ReversalTensor.F (scaled u b d e g i h ρ) x z = (1+x-z)*F u b d e g i ρ x z r := by
  rw [scaled, F_base _ _ _ _ _ _ _ _ _ _ hh hr]
  unfold F term
  ring

theorem scaled_H (u b d e g i h ρ x z r : R)
    (hh : 2*h = 1) (hr : (1+x-z)*r = (z-2*x)^2) :
    ReversalTensor.H (scaled u b d e g i h ρ) x z = (1+x-z)*H u d e ρ x z r := by
  rw [scaled, H_base _ _ _ _ _ _ _ _ _ _ hh hr]
  unfold H term
  ring

def crossTerm (x zj zk rj rk : R) :=
  (1+x-zj)*rk + (1+x-zk)*rj - 2*((zj-2*x)*(zk-2*x))

theorem pair_axis (x zj zk rj rk : R)
    (hj : (1+x-zj)*rj = (zj-2*x)^2) (hk : (1+x-zk)*rk = (zk-2*x)^2) :
    (1+x-zj)*(1+x-zk)*crossTerm x zj zk rj rk = (1-x)^2*(zj-zk)^2 := by
  unfold crossTerm
  linear_combination (1+x-zk)^2 * hj + (1+x-zj)^2 * hk

private theorem assemble_mul (z y f h : Fin 3 → R) (a b c e Δ : R)
    (ha : y 0*y 1*a = Δ*(z 0-z 1)^2) (hb : y 1*y 2*b = Δ*(z 1-z 2)^2)
    (hc : y 2*y 0*c = Δ*(z 2-z 0)^2) :
    ReversalTensor.tensor (fun j => y j*f j) (fun j => y j*h j) z e Δ =
      y 0*y 1*y 2 * (f 0*f 1*f 2 +
      ((h 0-f 0)*f 1*f 2 + (h 1-f 1)*f 2*f 0 + (h 2-f 2)*f 0*f 1) -
      ((e*a)*f 2 + (e*b)*f 0 + (e*c)*f 1)) := by
  simp only [ReversalTensor.tensor]
  linear_combination e*y 2*f 2*ha + e*y 0*f 0*hb + e*y 1*f 1*hc

def total (u b d e g i ρ x : R) (z r : Fin 3 → R) :=
  let f j := F u b d e g i ρ x (z j) (r j)
  let h j := H u d e ρ x (z j) (r j)
  let a j k := crossTerm x (z j) (z k) (r j) (r k)
  f 0*f 1*f 2 +
  ((h 0-f 0)*f 1*f 2 + (h 1-f 1)*f 2*f 0 + (h 2-f 2)*f 0*f 1) -
  ((e*ρ^2*a 0 1)*f 2 + (e*ρ^2*a 1 2)*f 0 + (e*ρ^2*a 2 0)*f 1)

theorem split (u b d e g i h ρ x : R) (z r : Fin 3 → R)
    (hh : 2*h = 1) (hr : ∀ j, (1+x-z j)*r j = (z j-2*x)^2) :
    ReversalTensor.invariantTensor (scaled u b d e g i h ρ) x z =
      (1+x-z 0)*(1+x-z 1)*(1+x-z 2) * total u b d e g i ρ x z r := by
  have he : (scaled u b d e g i h ρ) 4 = e*ρ^2 := rfl
  have hd : ReversalTensor.delta (ReversalTensor.alpha (scaled u b d e g i h ρ))
      (ReversalTensor.beta (scaled u b d e g i h ρ)) x = (1-x)^2 := by
    rw [scaled, alpha, beta, ReversalTensor.delta]
    ring
  have hf : (fun j => ReversalTensor.F (scaled u b d e g i h ρ) x (z j)) =
      (fun j => (1+x-z j)*F u b d e g i ρ x (z j) (r j)) := by
    funext j; exact scaled_F _ _ _ _ _ _ _ _ _ _ _ hh (hr j)
  have ht : (fun j => ReversalTensor.H (scaled u b d e g i h ρ) x (z j)) =
      (fun j => (1+x-z j)*H u d e ρ x (z j) (r j)) := by
    funext j; exact scaled_H _ _ _ _ _ _ _ _ _ _ _ hh (hr j)
  rw [ReversalTensor.invariantTensor, he, hd, hf, ht]
  exact assemble_mul z (fun j => 1+x-z j) (fun j => F u b d e g i ρ x (z j) (r j))
    (fun j => H u d e ρ x (z j) (r j)) _ _ _ (e*ρ^2) ((1-x)^2)
    (pair_axis x _ _ _ _ (hr 0) (hr 1))
    (pair_axis x _ _ _ _ (hr 1) (hr 2))
    (pair_axis x _ _ _ _ (hr 2) (hr 0))

end Algebraic
end Turns.RepeatDegree
