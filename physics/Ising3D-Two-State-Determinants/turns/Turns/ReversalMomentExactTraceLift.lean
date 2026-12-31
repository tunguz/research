import Turns.ReversalMomentExactTraceData

/-!
# Integer lifts of every Euler row of the normalized image

For arbitrary integral values there is no need to make the marked
parameters converge. Use a second marker evaluated at zero. Only its
coefficient polynomials enter the argument.
-/

noncomputable section
namespace Turns.ReversalMoment.Cone
open LastPole.Tensor
open Reversal.Poles (integers residue residue_char ClosedResidue norm_unit unit_iff_norm_one)
open scoped LaurentPolynomial

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

private def path (h x j q p e g b : integers K) : Fin 8 → Polynomial (integers K) :=
  open Polynomial in
  point ((1-X*C x)*C h) (X*C j) (X*C q) (X*C p) (X*C e) (X*C g) (X*C b)

private def center (y : Fin 8 → Polynomial (integers K)) : Reversal.Poles.Pt K :=
  fun i => Polynomial.eval₂ (integers K).subtype 0 (y i)

private def aux (y : Fin 8 → Polynomial (integers K)) : Marker (center y) where
  t := 0
  small := by simp
  y := y
  eval _ := rfl

def lift (h x j q p e g b : integers K) (m n : ℕ) : integers K :=
  ((aux (path h x j q p e g b)).poly n).coeff m

private theorem lift_reduce (y z : Fin 8 → Polynomial (integers K))
    (h : ∀ i, (y i).map residue = (z i).map residue) (m n : ℕ) :
    residue (((aux y).poly n).coeff m) = residue (((aux z).poly n).coeff m) := by
  rw [← Polynomial.coeff_map, ← Polynomial.coeff_map]
  let φ := Polynomial.mapRingHom (residue (K:=K))
  have hh : (fun i => φ ((aux y).y i)) = (fun i => φ ((aux z).y i)) := funext h
  change (φ ((aux y).poly n)).coeff m = (φ ((aux z).poly n)).coeff m
  rw [Marker.poly, Marker.poly, MvPolynomial.map_eval₂Hom, MvPolynomial.map_eval₂Hom, hh]

theorem lift_specialize (h x j q p e g b : integers K)
    (hx : residue x = 0) (hj : residue j = 0) (hq : residue q = 0) (m n : ℕ) :
    residue (lift h x j q p e g b m n) = residue (lift h 0 0 0 p e g b m n) := by
  apply lift_reduce
  intro i
  fin_cases i <;> simp [path, point, hx, hj, hq]

theorem nat_unit (h3 : ‖(3:K)‖ < 1) {k : ℕ} (hk : ¬ 3 ∣ k) :
    IsUnit (k : integers K) := by
  let _ := residue_char h3
  apply (unit_iff_norm_one _).mpr
  apply norm_unit
  rw [map_natCast, Ne, CharP.cast_eq_zero_iff]
  exact hk

theorem half_unit (h3 : ‖(3:K)‖ < 1) : ∃ h : integers K, 2*h = 1 :=
  (nat_unit h3 (by decide : ¬ 3 ∣ 2)).exists_right_inv

open PowerSeries
variable [CharZero K]

theorem raw_row (h x j q p e g b : integers K) (hh : 2*h=1) (m n : ℕ) (hn : 0 < n) :
    traceCoeff (raw (x:K) (j:K) (q:K) (p:K) (e:K) (g:K) (b:K) m) n =
      (lift h x j q p e g b m n : K) := by
  let M := aux (path h x j q p e g b)
  have hlog := log_match M h x j q p e g b hh rfl m (2*n)
  have ec (a : K) : Decay.expand (LaurentPolynomial.C a) = C a := by
    rw [Decay.expand, LaurentPolynomial.eval₂_C]
  rw [traceCoeff, raw, map_mul, ec, coeff_C_mul, project_bonds, ← hlog, mul_assoc,
    M.axis_log _ _ hn]
  change _ = (((M.poly n).coeff m) : K)
  ring

end Turns.ReversalMoment.Cone
