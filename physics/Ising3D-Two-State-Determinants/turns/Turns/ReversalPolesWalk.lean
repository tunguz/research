import Turns.ReversalRepeatBridge

/-!
# All integral walk rows in repeated-pole coordinates

The perturbation variable is the exact excess of the determinant above one.
A single polynomial substitution is used in all positive orders.
-/

noncomputable section
namespace Turns.Reversal.Poles.RepeatWalk
open Walk Repeated

variable {R S : Type*} [CommRing R] [CommRing S]

def input (v J : R) (x : Fin 6 → R) : Fin 9 → R :=
  let a := 1+x 0
  let c := x 0-1
  let f := c^2*v
  ![a,x 1,c,x 2,x 3,f,x 4,1+J-x 2-f+a*c,x 5]

def vars (v : R) : Fin 9 → Row R :=
  input (Polynomial.C (MvPolynomial.C v)) Polynomial.X (fun i => Polynomial.C (MvPolynomial.X i))

def integral (v : R) (n : ℕ) : Row R :=
  if n = 0 then 0 else MvPolynomial.eval₂Hom (Int.castRingHom _) (vars v) (T (2*n))

def W (K : Type*) [Field K] (n : ℕ) : Row K := integral ((2:K)⁻¹) n

theorem map_input (f : R →+* S) (v J : R) (x : Fin 6 → R) :
    f ∘ input v J x = input (f v) (f J) (f ∘ x) := by
  funext i
  fin_cases i <;> simp [input]


theorem map_integral (v : R) (n : ℕ) (hn : n ≠ 0) (f : Row R →+* S) :
    f (integral v n) = MvPolynomial.eval₂Hom (Int.castRingHom _)
      (input (f (Polynomial.C (MvPolynomial.C v))) (f Polynomial.X)
        (fun i => f (Polynomial.C (MvPolynomial.X i)))) (T (2*n)) := by
  rw [integral, ite_eq_right hn, MvPolynomial.map_eval₂Hom]
  exact MvPolynomial.eval₂Hom_congr (RingHom.ext_int _ _) (map_input f _ _ _) rfl

theorem map_integral_apply (v : R) (n : ℕ) (f : R →+* S) :
    (integral v n).map (MvPolynomial.map f) = integral (f v) n := by
  by_cases hn : n = 0
  · simp [integral,hn]
  change Polynomial.mapRingHom (MvPolynomial.map f) (integral v n) = _
  rw [map_integral _ n hn, integral, ite_eq_right hn]
  simp [vars, Polynomial.mapRingHom]

theorem W_constant {K : Type*} [Field K] (n : ℕ) (hn : n ≠ 0) :
    (W K n).map MvPolynomial.constantCoeff = MvPolynomial.eval₂Hom (Int.castRingHom _)
      (input (Polynomial.C ((2:K)⁻¹)) Polynomial.X 0) (T (2*n)) := by
  change Polynomial.mapRingHom MvPolynomial.constantCoeff (integral _ n) = _
  rw [map_integral _ n hn]
  simp [Polynomial.mapRingHom,Pi.zero_def]


theorem W_eval {K : Type*} [Field K] (n : ℕ) (hn : n ≠ 0) (x : Fin 6 → K) (J : K) :
    (W K n).eval₂ (MvPolynomial.eval x) J = MvPolynomial.eval₂Hom (Int.castRingHom _)
      (input ((2:K)⁻¹) J x) (T (2*n)) := by
  change Polynomial.eval₂RingHom (MvPolynomial.eval x) J (integral _ n) = _
  rw [map_integral _ n hn]
  simp [Polynomial.eval₂RingHom]

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

theorem integralRows (h₃ : ‖(3:K)‖ < 1) : IntegralRows (W K) := by
  let v : integers K := ⟨(2:K)⁻¹, show ‖(2:K)⁻¹‖ ≤ 1 by rw [norm_inv, Leading.norm_two h₃]; simp⟩
  have he (n : ℕ) : W K n = (integral v n).map (MvPolynomial.map (integers K).subtype) :=
    (map_integral_apply v n (integers K).subtype).symm
  intro n k d
  rw [he,Polynomial.coeff_map,MvPolynomial.coeff_map]
  exact ((integral v n).coeff k |>.coeff d).property


variable [CharZero K] {Q : ℚ} {s : K} {A B D : Mat K}

omit [IsUltrametricDist K] in
theorem input_eq (h : RepeatInput Q s A B D) :
    input ((2:K)⁻¹) ((A-D).det-1) (repeatTuple A B D) = Reversal.coords A B D := by
  have hc : A.trace-1-1 = D.trace := by linear_combination h.diff
  have hf : D.trace^2*(2:K)⁻¹ = D.det := by
    rw [← det_reversal h.rows.reversal]
    ring
  have hd : (A-D).det = A.det+D.det-A.trace*D.trace+(A*D).trace := by
    simp [Matrix.trace,Matrix.det_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
    ring
  funext i
  fin_cases i <;> simp [input, repeatTuple, Reversal.coords, hc, hf, hd]
  ring

omit [IsUltrametricDist K] in
theorem eval_rows (h : RepeatInput Q s A B D) (n : ℕ) (hn : 2 ≤ n) :
    (W K n).eval₂ (MvPolynomial.eval (repeatTuple A B D)) ((A-D).det-1) =
      (Q:K) * Pressure.z (2*n) * s^(2*n) := by
  rw [W_eval n (by omega),input_eq h,← eval_reduced A B D h.rows.reversal]
  exact h.rows.equation _ (by omega)

end Turns.Reversal.Poles.RepeatWalk
