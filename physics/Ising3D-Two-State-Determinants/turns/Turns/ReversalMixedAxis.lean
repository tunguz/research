import Turns.ReversalMixedAxisFixed
import Mathlib.Algebra.Polynomial.Div

/-!
# The regular axis factor at ρ=0

The perturbations E, ℓ, B-1 and Q-1 have positive T-degree.
Coefficients can be arbitrary power series in T and τ. As polynomials
in the unknown P, only the two reductions of A and C at T=0 matter.
-/
noncomputable section
namespace Turns.ReversalMixed.Axis
open PowerSeries
variable {R : Type*} [CommRing R]

def seedA : Polynomial (S R) := Polynomial.C Y * (Polynomial.X - Polynomial.C (2*Y))
def seedC : Polynomial (S R) := Polynomial.C (-tau)

/-- Reduce every coefficient of a polynomial in P at T=0. -/
def initial (f : Polynomial (S R)) : Polynomial R⟦X⟧ :=
  Polynomial.map constantCoeff f

theorem correction {f g : Polynomial (S R)} (h : initial f = initial g) :
    ∃ a : Polynomial (S R), ∀ z, f.eval z = g.eval z + X*a.eval z := by
  have hd : Polynomial.C X ∣ (f-g) := by
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro i
    have he := congrArg (fun p : Polynomial R⟦X⟧ => p.coeff i) h
    rw [X_dvd_iff,Polynomial.coeff_sub,map_sub,sub_eq_zero]
    simpa only [initial, Polynomial.coeff_map] using he
  obtain ⟨a,ha⟩ := hd
  refine ⟨a, fun z => ?_⟩
  rw [add_comm, ← sub_eq_iff_eq_add, ← Polynomial.eval_sub,ha,Polynomial.eval_C_mul]

theorem Agree.eval {n : ℕ} {x y : S R} (h : Agree n x y) (p : Polynomial (S R)) :
    Agree n (p.eval x) (p.eval y) :=
  dvd_trans h (Polynomial.sub_dvd_eval_sub x y p)

/-- The active quadratic at P independent of τ and G regular in τ. -/
def equation (E : S R) (D C A : Polynomial (S R)) (z : R⟦X⟧ × S R) : Prop :=
  E * D.eval (lift z.1) * z.2^2 + C.eval (lift z.1) * z.2 + A.eval (lift z.1) = 0

theorem solve_axis (E : S R) (D C A : Polynomial (S R))
    (hE : constantCoeff E = 0) (hC : initial C = initial seedC)
    (hA : initial A = initial seedA) :
    ∃! z, equation E D C A z := by
  obtain ⟨e,he⟩ := X_dvd_iff.mpr hE
  obtain ⟨c,hc⟩ := correction hC
  obtain ⟨a,ha⟩ := correction hA
  let H := fun p g : S R => e * D.eval p * g^2 + c.eval p * g + a.eval p
  have hH : Regular H := by
    intro n p q g j hp hg
    unfold H
    rw [pow_two,pow_two]
    exact ((((agree_refl e n).mul (hp.eval D)).mul (hg.mul hg)).add
      ((hp.eval c).mul hg)).add (hp.eval a)
  have rel (z : R⟦X⟧ × S R) :
      equation E D C A z ↔ plane z.1 z.2 - 2*Y^2 + X*H (lift z.1) z.2 = 0 := by
    unfold equation
    rw [he,hc,ha,seedC,seedA,Polynomial.eval_C,Polynomial.eval_mul,
      Polynomial.eval_C,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]
    unfold plane H
    ring_nf
  simp_rw [rel]
  exact solve H hH

theorem initial_solution {E : S R} {D C A : Polynomial (S R)}
    (hE : constantCoeff E = 0) (hC : initial C = initial seedC)
    (hA : initial A = initial seedA) {z : R⟦X⟧ × S R} (hz : equation E D C A z) :
    constantCoeff z.1 = 2 ∧ constantCoeff z.2 = -2*(1+X) := by
  obtain ⟨c,hc⟩ := correction hC
  obtain ⟨a,ha⟩ := correction hA
  unfold equation at hz
  rw [hc,ha,seedC,seedA,Polynomial.eval_C,Polynomial.eval_mul,
    Polynomial.eval_C,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C] at hz
  have hL : constantCoeff (lift z.1) = PowerSeries.C (constantCoeff z.1) := by
    rw [← coeff_zero_eq_constantCoeff_apply, lift, coeff_map, coeff_zero_eq_constantCoeff_apply]
  have h := congrArg constantCoeff hz
  simp only [map_mul, hE, zero_mul, map_add, zero_add, map_neg, tau, constantCoeff_C,
    constantCoeff_X, add_zero, Y, map_one, map_sub, map_ofNat, hL, map_zero] at h
  have hp := congrArg constantCoeff h
  simp only [map_add,map_mul,map_sub,map_neg,map_zero,map_one,map_ofNat,constantCoeff_X,
    constantCoeff_C,neg_zero,zero_mul,zero_add,add_zero,one_mul,mul_one,sub_eq_zero] at hp
  refine ⟨hp, X_mul_cancel ?_⟩
  rw [hp,map_ofNat] at h
  linear_combination -h

/-- The Laurent factorization is a polynomial identity once VU=1. -/
theorem factor (E D C A G V U : R) (he : E*D*G^2+C*G+A = 0) (hvu : V*U = 1) :
    E*A*U + C + D*V = (C + D*(E*G) + D*V)*(1 - (E*G)*U) := by
  linear_combination E*U*he + D*E*G*hvu

end Turns.ReversalMixed.Axis
