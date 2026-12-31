import Turns.ReversalStraightConvSelect
import Turns.ReversalStraightConvSafe

/-!
# Diagonal extraction and the radial factor

For each fixed degree n the diagonal is a finite sum. Extracting
the two parameters separately makes the shift by Y explicit. The
two possible degree increments, from ρ and α respectively, contribute
Y times the previous diagonal and the previous diagonal.
-/
noncomputable section
namespace Turns.Reversal.Straight.First.Face.Linear
open PowerSeries ProjectionMoments ProjectionMoments.Pole Finset

variable {R : Type*} [CommRing R]

def shift (F : Double (Explicit.A (R⟦X⟧))) (n : ℕ) : PS R :=
  ∑ ab ∈ antidiagonal n, X^ab.2 * select F (n+1) ab.1 ab.2

def axisFactor (R : Type*) [CommRing R] (i : Fin 3) : Double (Explicit.A (R⟦X⟧)) :=
  1 - X + X*C (C (V i)) + X*C (X*C (const (C (C X) - C X)))

private def increment (z : R⟦X⟧⟦X⟧) : Double (Explicit.A (R⟦X⟧)) :=
  C (X * C (const (C z)))

private theorem after_X {S : Type*} [CommRing S] (k : ℕ) (P : S⟦X⟧) :
    coeff (k+1) (P*X) = coeff k P := by simp

private theorem at_X {S : Type*} [CommRing S] (P : S⟦X⟧) :
    coeff 0 (P*X) = 0 := by simp [coeff_zero_eq_constantCoeff_apply]

variable (F : Double (Explicit.A (R⟦X⟧)))

private theorem increment_coeff (z : R⟦X⟧⟦X⟧) (n a r y : ℕ) (e : Exponents) (s : ℕ) :
    coeff s ((coeff y (select (F * increment z) (n+1) a r)).coeff e) =
      coeff r (coeff a (coeff s ((coeff n (coeff y F)).coeff e) * z)) := by
  rw [select_coeff,increment,coeff_mul_C,← mul_assoc,coeff_mul_C,after_X,const,
      AddMonoidAlgebra.coeff_mul_single_zero,coeff_mul_C]

private theorem rho_zero (n a : ℕ) :
    select (F * increment (C X)) (n+1) a 0 = 0 := by
  ext1 y
  apply AddMonoidAlgebra.ext
  ext1 e
  ext1 s
  rw [increment_coeff,coeff_mul_C,at_X]
  simp

private theorem rho_succ (n a r : ℕ) :
    select (F * increment (C X)) (n+1) a (r+1) = select F n a r := by
  ext1 y
  apply AddMonoidAlgebra.ext
  ext1 e
  ext1 s
  rw [increment_coeff,coeff_mul_C,after_X,select_coeff]

private theorem alpha_zero (n r : ℕ) :
    select (F * increment X) (n+1) 0 r = 0 := by
  ext1 y
  apply AddMonoidAlgebra.ext
  ext1 e
  ext1 s
  rw [increment_coeff,at_X]
  simp

private theorem alpha_succ (n a r : ℕ) :
    select (F * increment X) (n+1) (a+1) r = select F n a r := by
  ext1 y
  apply AddMonoidAlgebra.ext
  ext1 e
  ext1 s
  rw [increment_coeff,after_X,select_coeff]

private theorem rho_shift (n : ℕ) :
    shift (F * increment (C X)) (n+1) = shift F n * X := by
  rw [shift,Finset.Nat.sum_antidiagonal_succ',rho_zero,mul_zero,zero_add,
      shift,Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [rho_succ,pow_succ,mul_right_comm]

private theorem alpha_shift (n : ℕ) :
    shift (F * increment X) (n+1) = shift F n := by
  rw [shift,Finset.Nat.sum_antidiagonal_succ,alpha_zero,mul_zero,zero_add,shift]
  exact Finset.sum_congr rfl (fun _ _ => by rw [alpha_succ])

private theorem rho_origin : shift (F * increment (C X)) 0 = 0 := by
  simp [shift,rho_zero]

private theorem alpha_origin : shift (F * increment X) 0 = 0 := by
  simp [shift,alpha_zero]

theorem shift_poly (h : Pole.Poly F) (n : ℕ) : Pole.Poly (shift F n) := by
  rw [shift]
  exact Pole.Poly.sum _ _ fun ab _ =>
    (Pole.Poly.X.pow ab.2).mul (select_poly F h (n+1) ab.1 ab.2)

theorem shift_add (G : Double (Explicit.A (R⟦X⟧))) (n : ℕ) :
    shift (F+G) n = shift F n + shift G n := by
  simp only [shift,select_add,mul_add,Finset.sum_add_distrib]

theorem shift_sub (G : Double (Explicit.A (R⟦X⟧))) (n : ℕ) :
    shift (F-G) n = shift F n - shift G n := by
  simp only [shift,select_sub,mul_sub,Finset.sum_sub_distrib]

theorem shift_mul_X (n : ℕ) : shift (F*X) n = shift F n * X := by
  simp only [shift,select_mul_X,Finset.sum_mul,mul_assoc]

theorem shift_mul_V (i : Fin 3) (n : ℕ) :
    shift (F*C (C (V i))) n = shift F n * C (V i) := by
  simp only [shift,select_mul_V,Finset.sum_mul,mul_assoc]

private theorem split_axis (i : Fin 3) :
    F * axisFactor R i =
      (F - F * X + (F*X)*C (C (V i))) +
        ((F * increment (C X)) * X - (F * increment X) * X) := by
  have hs (u v : R⟦X⟧⟦X⟧⟦X⟧) : const (u-v) = const u - const v := by
    apply AddMonoidAlgebra.ext
    ext1 e
    simp only [const,AddMonoidAlgebra.coeff_single,AddMonoidAlgebra.coeff_sub,
      Finsupp.sub_apply,Finsupp.single_apply]
    split <;> simp
  have he (z u : R⟦X⟧⟦X⟧) : C (X*C (const (C z-C u))) = increment z - increment u := by
    rw [hs,map_sub,mul_sub,map_sub]
    rfl
  rw [axisFactor,he]
  ring

/-- Multiplication by an axial denominator gives the radial recurrence
exactly, including its boundary at the zeroth diagonal. -/
theorem shift_axis (i : Fin 3) : shift (F * axisFactor R i) = radialStep i (shift F) := by
  funext n
  rw [split_axis]
  simp only [shift_add,shift_sub,shift_mul_X,shift_mul_V,radialStep,L₀]
  cases n with
  | zero => rw [rho_origin,alpha_origin,ite_eq_left rfl]; ring
  | succ n => rw [rho_shift,alpha_shift,ite_eq_right (Nat.succ_ne_zero _),Nat.succ_sub_one]; ring

end Turns.Reversal.Straight.First.Face.Linear
