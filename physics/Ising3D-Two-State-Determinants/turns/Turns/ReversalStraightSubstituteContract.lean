import Turns.ReversalStraightSubstituteZero
import Turns.ReversalStraightResonanceFrozen
import Turns.ReversalStraightActive

/-! # Exact contraction of the projected frozen determinant

Only inverse active phases appear in the frozen determinant. They are
represented by ordinary polynomial variables before evaluating at 0 and 1.
In particular, no Laurent variable is ever sent to zero.
-/
noncomputable section
namespace Turns.Reversal.Straight.Mark.Projection
open scoped LaurentPolynomial PowerSeries Polynomial
open Boundary.Active

variable {K : Type*} [Field K] {R S : Type*} [CommRing R] [CommRing S]

private def push : P K[X] →+* Coeff K :=
  (AddMonoidAlgebra.mapRingHom ProjectionMoments.Exponents Polynomial.toLaurent).comp phases

private theorem push_monomial (d : Fin 3 →₀ ℕ) (a : K[X]) :
    push (MvPolynomial.monomial d a) =
      AddMonoidAlgebra.single (invExponent d) (Polynomial.toLaurent a) := by
  rw [push,RingHom.comp_apply,phases_monomial,AddMonoidAlgebra.mapRingHom_single]

private theorem push_C (a : K[X]) :
    push (MvPolynomial.C a) = ProjectionMoments.const (Polynomial.toLaurent a) := by
  rw [MvPolynomial.C_apply,push_monomial,map_zero]; rfl

private theorem push_X (i : Fin 3) :
    push (K:=K) (MvPolynomial.X i) = ProjectionMoments.W i := by
  rw [MvPolynomial.X,push_monomial,map_one,ProjectionMoments.W]
  fin_cases i <;> simp [invExponent, ProjectionMoments.axis]

private theorem kernel_zero (k : ℕ) (d : Fin 3 →₀ ℕ) :
    PowerSeries.coeff 0 (kernel K k (invExponent d)) =
      (if 1 ≤ k then (0:K)^d 0 - 1 else 1) *
      (if 2 ≤ k then (0:K)^d 1 - 1 else 1) *
      (if 3 ≤ k then (0:K)^d 2 - 1 else 1) := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have hz (m : ℕ) : PowerSeries.constantCoeff (ProjectionMoments.xi K (-↑m)) = (0:K)^m - 1 := z_eq m
  simp only [kernel,invExponent,AddMonoidHom.coe_mk,ZeroHom.coe_mk,map_mul,
    apply_ite (PowerSeries.constantCoeff (R:=K)),map_one,hz]

private theorem contract_push (k : ℕ) (F : P K[X]) :
    evalOne K (contract K k 0 (push F)) = (factor k : K) * (atAxes k F).eval 1 := by
  induction F using MvPolynomial.induction_on' with
  | monomial d a =>
    rw [push_monomial,contract_single,multiplier,kernel_zero,atAxes_monomial]
    simp only [evalOne,map_mul,LaurentPolynomial.eval₂_C,LaurentPolynomial.eval₂_T,
      Units.val_one, one_zpow,one_mul,RingHom.id_apply,LaurentPolynomial.eval₂_toLaurent,
      show Polynomial.eval₂ (RingHom.id K) (1:K) a = a.eval 1 from rfl]
    simp only [Polynomial.eval_mul,apply_ite (Polynomial.eval (R:=K) 1),Polynomial.eval_sub,
      Polynomial.eval_pow,Polynomial.eval_zero,Polynomial.eval_one]
    ring
  | add f g hf hg =>
    rw [map_add,map_add,map_add,atAxes_add,Polynomial.eval_add,mul_add,hf,hg]

private theorem axes_three (F : P R) :
    atAxes 3 F = ((ev 0 0 0 F - ev 0 0 1 F) - (ev 0 1 0 F - ev 0 1 1 F)) -
      ((ev 1 0 0 F - ev 1 0 1 F) - (ev 1 1 0 F - ev 1 1 1 F)) := by
  induction F using MvPolynomial.induction_on' with
  | monomial d a => simp [atAxes_monomial,ev_monomial]; ring
  | add f g hf hg => simp only [atAxes_add,map_add,hf,hg]; ring

private theorem pole_map (f : R →+* S) (i : Fin 3) (p : Option R) :
    AddMonoidAlgebra.mapRingHom Deg f (Frozen.pole i p) =
      Frozen.pole i (p.map f) := by
  cases p <;> simp [Frozen.pole,axis,AddMonoidAlgebra.mapRingHom_single]

private theorem shift_map (f : R →+* S) (p : Option R) :
    f (Frozen.shift p) = Frozen.shift (p.map f) := by
  cases p <;> simp [Frozen.shift]

private theorem frozen_map (f : R →+* S) (x : R) (p q r : Option R) :
    AddMonoidAlgebra.mapRingHom Deg f (Frozen.frozen x p q r) =
      Frozen.frozen (f x) (p.map f) (q.map f) (r.map f) := by
  simp only [Frozen.frozen,Tensor.Resonance.core,Tensor.tri,map_add,map_mul,
    map_one,map_sub,map_ofNat,pole_map,param,C,tau,AddMonoidAlgebra.mapRingHom_single,shift_map]

private theorem log_map (f : R →+* S) (n : ℕ) (t : ℕ → R) (F : Rep R) :
    AddMonoidAlgebra.mapRingHom Deg f (logSum n t F) =
      logSum n (fun j => f (t j)) (AddMonoidAlgebra.mapRingHom Deg f F) := by
  simp only [logSum,C,map_sum,map_mul,map_pow,map_sub,map_one,AddMonoidAlgebra.mapRingHom_single]

private def mask (k i : ℕ) (x : R) : Option R := if i < k then some x else none

private theorem mask_map (k i : ℕ) (x : R) (f : R →+* S) :
    (mask k i x).map f = mask k i (f x) := by unfold mask; split <;> rfl

private def polyLog (K : Type*) [Field K] (n k : ℕ) : Rep (P K[X]) :=
  logSum n (fun j => MvPolynomial.C (Polynomial.C (Frozen.logScale K j / 3)))
    (Frozen.frozen (MvPolynomial.C Polynomial.X)
      (mask k 0 (MvPolynomial.X 0)) (mask k 1 (MvPolynomial.X 1))
      (mask k 2 (MvPolynomial.X 2)))

private theorem push_weight (j : ℕ) :
    push (MvPolynomial.C (Polynomial.C (Frozen.logScale K j / 3))) = logWeight K j := by
  rw [push_C,Polynomial.toLaurent_C,logWeight,Frozen.logScale,div_div, mul_comm (j : K) 3]

private theorem poly_push (n k : ℕ) (d : Deg) :
    push ((polyLog K n k).coeff d) =
    (logSum n (logWeight K) (Frozen.frozen (ProjectionMoments.const (LaurentPolynomial.T 1))
      (if 0 < k then some (ProjectionMoments.W 0) else none)
      (if 1 < k then some (ProjectionMoments.W 1) else none)
      (if 2 < k then some (ProjectionMoments.W 2) else none))).coeff d := by
  rw [← AddMonoidAlgebra.coeff_mapRingHom,polyLog,log_map,frozen_map]
  simp only [push_weight,mask_map,push_X]
  simp only [push_C,Polynomial.toLaurent_X,mask]

private theorem poly_ev (n k : ℕ) (d : Deg) (a b c : K) :
    ev (Polynomial.C a) (Polynomial.C b) (Polynomial.C c) ((polyLog K n k).coeff d) =
    (Frozen.frozenLog n (mask k 0 a) (mask k 1 b) (mask k 2 c)).coeff d := by
  rw [← AddMonoidAlgebra.coeff_mapRingHom,polyLog,log_map,frozen_map]
  simp only [mask_map,ev,MvPolynomial.eval_X,MvPolynomial.eval_C,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,Frozen.frozenLog,Frozen.divided]
  rfl

private theorem coeff_nat_mul (n : ℕ) (f : Rep R) (d : Deg) :
    ((n : Rep R) * f).coeff d = n * f.coeff d := by
  rw [← nsmul_eq_mul,AddMonoidAlgebra.coeff_smul_apply,nsmul_eq_mul]

private theorem coeff_ofNat_mul (n : ℕ) [n.AtLeastTwo] (f : Rep R) (d : Deg) :
    ((ofNat(n) : Rep R) * f).coeff d = ofNat(n) * f.coeff d :=
  coeff_nat_mul n f d

private theorem axes_diff (n k : ℕ) (hk : k < 4) (d : Deg) :
    ((factor k : K[X]) * atAxes k ((polyLog K n k).coeff d)) =
      (Frozen.differences (K:=K) n k).coeff d := by
  have h000 := poly_ev n k d (0:K) 0 0
  have h001 := poly_ev n k d (0:K) 0 1
  have h010 := poly_ev n k d (0:K) 1 0
  have h011 := poly_ev n k d (0:K) 1 1
  have h100 := poly_ev n k d (1:K) 0 0
  have h101 := poly_ev n k d (1:K) 0 1
  have h110 := poly_ev n k d (1:K) 1 0
  have h111 := poly_ev n k d (1:K) 1 1
  simp only [map_zero,map_one] at h000 h001 h010 h011 h100 h101 h110 h111
  have hf0 : factor 0 = 1 := by decide
  have hf1 : factor 1 = 6 := by decide
  have hf2 : factor 2 = 12 := by decide
  have hf3 : factor 3 = 8 := by decide
  interval_cases k <;> simp only [atAxes_zero,atAxes_one,atAxes_two,axes_three,h000,h001,
    h010,h011,h100,h101,h110,h111,Frozen.differences,Frozen.delta,hf0,hf1,hf2,hf3,
    mask, ↓reduceIte, Nat.not_lt_zero, Nat.reduceLT, Nat.cast_one,one_mul,
    Nat.cast_ofNat,coeff_ofNat_mul,AddMonoidAlgebra.coeff_sub_apply]
  ring

theorem contract_frozen (n k : ℕ) (hk : k < 4) (d : Deg) :
    evalOne K (contract K k 0
      ((logSum n (logWeight K) (Frozen.frozen (ProjectionMoments.const (LaurentPolynomial.T 1))
        (if 0 < k then some (ProjectionMoments.W 0) else none)
        (if 1 < k then some (ProjectionMoments.W 1) else none)
        (if 2 < k then some (ProjectionMoments.W 2) else none))).coeff d)) =
      ((Frozen.differences (K:=K) n k).coeff d).eval 1 := by
  rw [← poly_push,contract_push,← axes_diff n k hk,Polynomial.eval_mul,Polynomial.eval_natCast]

end Turns.Reversal.Straight.Mark.Projection
