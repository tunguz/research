import Turns.ReversalRepeatFinLinkBase
import Turns.ReversalRepeatInitial
import Mathlib.RingTheory.PowerSeries.Expand

/-! # Transport of the repeated-root weight through the primary reduction -/
noncomputable section
namespace Turns.Reversal.Poles.Secondary
open MvPolynomial

variable {k : Type*} [Field k] [CharP k 3]

abbrev Series (k : Type*) [Field k] := PowerSeries k

def embed (k : Type*) [Field k] [CharP k 3] : ZMod 3 →+* Series k :=
  PowerSeries.C.comp (Residue.embed k)

def grade {σ : Type*} (w : σ → ℕ) (p : σ → k) (i : σ) : Series k :=
  PowerSeries.C (p i) * PowerSeries.X ^ w i

theorem graded_eval {σ : Type*} (w : σ → ℕ) (p : σ → k) (n : ℕ)
    (f : MvPolynomial σ (ZMod 3)) :
    eval₂Hom (Residue.embed k) p (weightedHomogeneousComponent w n f) =
      PowerSeries.coeff n (eval₂Hom (embed k) (grade w p) f) := by
  rw [weightedHomogeneousComponent_apply, map_sum, Finset.sum_filter]
  change _ = PowerSeries.coeff n (MvPolynomial.eval₂ (embed k) (grade w p) f)
  rw [eval₂_eq,map_sum]
  refine Finset.sum_congr rfl ?_
  intro d hd
  simp only [grade,embed,RingHom.comp_apply,mul_pow,← pow_mul,Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← map_pow, ← map_prod,PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow, eval₂Hom_monomial, Finsupp.weight_apply,Finsupp.sum,
    Finsupp.prod,smul_eq_mul,Nat.mul_comm (d _)]
  split <;> simp_all [eq_comm]

def scaled {S : Type*} [CommRing S] (v : Fin 6 → S) : Fin 8 → S :=
  ![1+v 0,v 1,2*(v 0-1),v 2,v 3,v 4,2*((v 0)^2-1)+v 0-v 2,v 5]

def values (p : Fin 6 → k) := scaled (grade Repeated.weight p)

def point (p : Fin 6 → k) : Pt k := ![p 4,p 2,p 3,p 1,p 0,0,1,0]

theorem three : (3 : Series k) = 0 := by
  have hc : (3 : k) = 0 := by simpa using CharP.cast_eq_zero k 3
  simpa only [map_ofNat, map_zero] using congrArg PowerSeries.C hc

theorem scaled_insert {S : Type*} [CommRing S] (v : Fin 6 → S) (h3 : (3 : S) = 0) :
    evalZ (scaled v) ∘ insert = RepeatWalk.input (-1) 0 v := by
  funext i
  fin_cases i <;> simp [evalZ,insert,scaled,RepeatWalk.input]
  · linear_combination (v 0 - 1)*h3
  · linear_combination 3*(v 0 - 1)^2*h3
  · linear_combination (v 0 - 1)*h3

def Z (p : Fin 6 → k) (n : ℕ) := evalZ (values p) (reduced n)

theorem eval_initial (p : Fin 6 → k) (n : ℕ) :
    eval₂Hom (Residue.embed k) p (RepeatWalk.reducedInitial n) =
      PowerSeries.coeff n (Z p (2*n)) := by
  rw [RepeatWalk.reducedInitial, graded_eval,map_eval₂Hom]
  unfold Z reduced values
  rw [map_eval₂Hom]
  apply congrArg (PowerSeries.coeff n)
  apply eval₂Hom_congr (RingHom.ext_int _ _) _ rfl
  change eval₂Hom (embed k) (grade Repeated.weight p) ∘ RepeatWalk.input (C (-1)) 0 X =
    evalZ (scaled (grade Repeated.weight p)) ∘ insert
  rw [scaled_insert _ three, RepeatWalk.map_input]
  simp [Function.comp_def]

def Root (R : ℕ → Poly) (p : Fin 6 → k) (n : ℕ) :=
  eval₂Hom (embed k) (values p) (row R n)

variable {U : ZPoly} {R : ℕ → Poly}

theorem root_spec (hd : Decoded U R) (p : Fin 6 → k) {n : ℕ} (hn : active n) (hu : n ≠ 18) :
    (Root R p n) ^ Residue.rootExponent n = Z p n := by
  rw [Root,← map_pow, hd.roots n hn, ite_eq_right hu]
  change eval₂ (embed k) (values p) (MvPolynomial.map _ _) = eval₂ _ _ _
  rw [eval₂_map,RingHom.ext_int ((embed k).comp (Int.castRingHom _)) (Int.castRingHom _)]

theorem root_eighteen (hd : Decoded U R) (p : Fin 6 → k) :
    Z p 18 = Z p 6 ^ 3 := by
  have he := hd.eval_divided (values p)
  rw [three,zero_mul] at he
  exact sub_eq_zero.mp he.symm

theorem root_eval (p : Fin 6 → k) (q : ℤ) (hq : p 5 = -q) (n : ℕ) :
    atP (point p) (initial R q n) = PowerSeries.coeff
      (n / Residue.rootExponent n / 2) (Root R p n) := by
  rw [atP,initial,graded_eval,map_eval₂Hom,Root]
  apply congrArg (PowerSeries.coeff _)
  apply eval₂Hom_congr _ _ rfl
  · exact RingHom.ext fun _ => eval₂Hom_C _ _ _
  · funext i
    fin_cases i <;> simp [substitute,weight,point,values,scaled,grade,Repeated.weight,hq]
    change eval₂Hom (embed k) _ (q : Poly) = _
    rw [map_intCast]

theorem cube_coeff (S : Series k) (m : ℕ) :
    PowerSeries.coeff (3*m) (S^3) = (PowerSeries.coeff m S)^3 := by
  rw [← PowerSeries.map_frobenius_expand 3 (by decide),PowerSeries.coeff_map,
    PowerSeries.coeff_expand_mul,frobenius_def]

end Turns.Reversal.Poles.Secondary
