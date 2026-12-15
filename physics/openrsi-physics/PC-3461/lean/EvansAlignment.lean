import EvansScaleTest

/-! Real meaning of the exact coefficient tests. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
open Finset
noncomputable section
namespace PC3461.Evans.Symbol

def arg : Side → ℝ → ℝ
  | .inner => id
  | .outer => fun y => y⁻¹

def orientation : Side → ℝ
  | .inner => 1
  | .outer => -1

def diagonal (b : Side) (s : Rate) (y : ℝ) : Fin 20 → ℝ :=
  Fin.append (fun i => (Pack.weights b i:ℝ)/4) (fun i => match b with
  | .inner => (Pack.weights b i:ℝ)/4 * (1 + k s * y⁻¹)
  | .outer => (Pack.weights b i:ℝ)/4)

def logarithmic (b : Side) (s : Rate) (y : ℝ) (i : Fin 20) : ℝ :=
  match b with
  | .inner =>
    (k s * y⁻¹ + 685/2184 * k s) * diagonal .inner s y i -
      Fin.append (fun _ : Fin 10 => (0:ℝ)) (fun l =>
        (Pack.weights .inner l:ℝ)/4 * (k s * y⁻¹)) i
  | .outer => (-2) * diagonal .outer s y i

def coeff (y u : ℝ) (i j : Fin 20) := (evolution i j).val y u

variable (s : Rate) {y : ℝ} (hy : 0 < y)

theorem monomial_val (j : Fin 6) :
    (monomial j).val (here s y hy) = Arb.mono s j := by
  have h := quadratic s hy
  fin_cases j <;> norm_num [monomial, Arb.mono, h,Den.val,div_eq_mul_inv, here]
  exact h

theorem terms_val (a : Pack.Terms) :
    (terms a).val (here s y hy) = Pack.evaluate s a := by
  induction a with
  | nil => simp [terms,Pack.evaluate]
  | cons u a ih =>
    obtain ⟨i,j⟩ := u
    rw [terms, Scalar.val_add,Scalar.val_mul,Scalar.val_int,monomial_val,ih,Pack.evaluate]

theorem coord_val (b : Side) : (coordinate b).val (here s y hy) = arg b y := by
  cases b <;> simp [arg,coordinate,Den.val,here]

theorem signed_val (b : Side) :
    (signed b).val (here s y hy) = orientation b * arg b y := by
  cases b <;> simp [arg,orientation,signed,Den.val,here]

theorem poly_val (b : Side) (a : Fin 20 → Pack.Form) :
    (poly b a).val (here s y hy) =
    Pack.value (fun i => (a i).eval s) (arg b y) := by
  simp only [poly, Scalar.val_sum,Scalar.val_mul,Scalar.val_pow,coord_val, Pack.value,
    form,terms_val, Scalar.val_unitFrac,Pack.Form.eval,div_eq_mul_inv]

theorem scale_val (b : Side) (i : Fin 20) :
    (physicalScale b i).val (here s y hy) = diagonal b s y i := by
  induction i using Fin.addCases (m := 10) (n := 10) with
  | left i => rw [physicalScale,diagonal,Fin.append_left,Fin.append_left]; norm_num
  | right i =>
    rw [physicalScale,diagonal,Fin.append_right,Fin.append_right]
    cases b <;> norm_num [Den.val,here]

theorem change_val (b : Side) (i : Fin 20) :
    (logChange b i).val (here s y hy) = logarithmic b s y i := by
  cases b
  · induction i using Fin.addCases (m := 10) (n := 10) with
    | left i =>
      rw [logChange,logarithmic,Fin.append_left,Fin.append_left]
      rw [Scalar.val_sub,Scalar.val_mul,scale_val]
      norm_num [Den.val,here]
    | right i =>
      rw [logChange,logarithmic,Fin.append_right,Fin.append_right]
      rw [Scalar.val_sub,Scalar.val_mul,scale_val]
      norm_num [Den.val,here]
  · rw [logChange,logarithmic,Scalar.val_mul,scale_val]
    congr 1
 
include hy in
theorem pointwise {b : Side} {i : Fin 20} (ha : Aligned b i) (j : Fin 20) :
    let x := arg b y
    let T := Pack.system b s
    let g := Pack.value T.g x
    (if i = j then logarithmic b s y i else 0) * g +
      diagonal b s y i * (orientation b * x) * Pack.value (T.a i j) x =
      coeff y (w s) i j * diagonal b s y j * g := by
  have h := Scalar.sound (ha j) (here s y hy)
  have ht : (if i = j then logChange b i else 0).val (here s y hy) =
      if i = j then logarithmic b s y i else 0 := by split <;> simp [change_val]
  simp only [residual,Scalar.val_sub,Scalar.val_add,Scalar.val_mul,ht,scale_val,signed_val,
    poly_val,Fraction.apply_eq _ (evolution_radial _ _) (u := Scalar.m)
      (p := here s y hy) (quadratic s hy)] at h
  exact sub_eq_zero.mp h

#print axioms poly_val
#print axioms pointwise
end PC3461.Evans.Symbol
