import Turns.ReversalProjectionMomentsLog

/-! # Total parameter grading of the displayed quotient

We place ℓ, ρ and a₀ in positive parameter degree and retain the existing
marker on p,q,E. The phase algebra is lifted coefficient by coefficient.
-/

noncomputable section
namespace Turns.Reversal.ProjectionMoments.Pole
open PowerSeries Input.Formula

variable {R : Type*} [CommRing R]
def lift (R : Type*) [CommRing R] :
    Phases (R⟦X⟧) →+* PowerSeries (Phases R) :=
  AddMonoidAlgebra.liftNCRingHom (PowerSeries.map (algebraMap R (Phases R)))
    (C.toMonoidHom.comp (AddMonoidAlgebra.of R Exponents)) (fun _ _ => Commute.all _ _)

theorem coeff_lift (x : Phases (R⟦X⟧)) (d : ℕ) (u : Exponents) :
    (coeff d (lift R x)).coeff u = coeff d (x.coeff u) := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single v a =>
    rw [lift, AddMonoidAlgebra.liftNCRingHom_single]
    change (coeff d (PowerSeries.map (algebraMap R (Phases R)) a *
      C (AddMonoidAlgebra.single v 1))).coeff u = _
    rw [coeff_mul_C, coeff_map]
    change (AddMonoidAlgebra.single (0 : Exponents) (coeff d a) *
      AddMonoidAlgebra.single v 1).coeff u = _
    rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one,
      AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply, Finsupp.single_apply]
    split <;> simp

theorem lift_bounded {P : Phases R⟦X⟧} {n : ℕ} (h : Bounded P n) (k : ℕ) :
    Bounded (coeff k (lift R P)) n := by
  intro e he
  apply h
  apply Finsupp.mem_support_iff.mpr
  intro hz
  exact Finsupp.mem_support_iff.mp he (by rw [coeff_lift, hz, map_zero])

def φ (R : Type*) [CommRing R] : Phases R⟦X⟧ →+* Double R := C.comp (lift R)

theorem zero_good {P : Phases R⟦X⟧} (h : Bounded P 0) : Good (φ R P) :=
  good_C (fun k => (lift_bounded h k).mono (Nat.zero_le k))

theorem once_good {P : Phases R⟦X⟧} (h : Bounded P 1) :
    Good (φ R P * C X) := by
  rw [φ, RingHom.comp_apply, ← map_mul C]
  apply good_C
  intro k
  cases k with
  | zero =>
    rw [coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_X, mul_zero]
    exact bounded_zero
  | succ k =>
    rw [coeff_succ_mul_X]
    exact (lift_bounded h k).mono (by omega)

variable (A : Input R⟦X⟧)

def graded : Double R := value A (φ R) X (C X)

theorem L_good (i : Fin 3) : Good (L A (φ R) X i) := by
  unfold L
  exact good_one.add (good_X.mul (zero_good (bounded_sub (cc _) ((cc _).mul (A.w_bound i)))))

theorem H_good (i : Fin 3) : Good (H A (φ R) X (C X) i) := by
  unfold H
  exact (L_good A i).add (good_X.mul
    (once_good (bounded_sub ((cc _).mul (A.S_bound i)) ((cc _).mono (Nat.zero_le _)))))

theorem F_good (i : Fin 3) : Good (F A (φ R) X (C X) i) := by
  unfold F
  exact ((L_good A i).add (good_X.mul
    (zero_good (((cc _).mul (A.w_bound i)).add (cc _))))).add (good_X.mul
    (once_good (bounded_sub ((cc _).mul (A.S_bound i)) ((cc _).mono (Nat.zero_le _)))))

theorem pair_good (i j : Fin 3) : Good (pairTerm A (φ R) X (C X) i j) := by
  unfold pairTerm
  exact (good_X.pow 2).mul (once_good ((cc _).mul (A.pair_bound i j)))

theorem delta_good (i j k : Fin 3) : Good (delta A (φ R) X (C X) i j k) :=
  ((((H_good A i).sub (F_good A i)).mul (F_good A j)).mul (F_good A k)).sub
    ((pair_good A i j).mul (F_good A k))

theorem graded_good : Good (graded A) :=
  (((((F_good A 0).mul (F_good A 1)).mul (F_good A 2)).add (delta_good A 0 1 2)).add
    (delta_good A 1 2 0)).add (delta_good A 2 0 1)

theorem graded_constant : constantCoeff (graded A) = 1 := by
  simp [graded, value, delta, pairTerm, H, F, L]

theorem graded_poly : Poly (graded A) := by
  have hl (i : Fin 3) : Poly (L A (φ R) X i) :=
    Poly.one.add (Poly.X.mul (Poly.const _))
  have hh (i : Fin 3) : Poly (H A (φ R) X (C X) i) :=
    (hl i).add (Poly.X.mul ((Poly.const _).mul (Poly.const _)))
  have hf (i : Fin 3) : Poly (F A (φ R) X (C X) i) :=
    ((hl i).add (Poly.X.mul (Poly.const _))).add (Poly.X.mul ((Poly.const _).mul (Poly.const _)))
  have hd (i j k : Fin 3) : Poly (delta A (φ R) X (C X) i j k) :=
    ((((hh i).sub (hf i)).mul (hf j)).mul (hf k)).sub
      (((Poly.X.pow 2).mul ((Poly.const _).mul (Poly.const _))).mul (hf k))
  exact (((((hf 0).mul (hf 1)).mul (hf 2)).add (hd 0 1 2)).add (hd 1 2 0)).add (hd 2 0 1)

end Turns.Reversal.ProjectionMoments.Pole
