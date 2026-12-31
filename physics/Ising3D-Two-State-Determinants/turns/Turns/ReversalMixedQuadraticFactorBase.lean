import Turns.ReversalMixedQuadraticDefs

/-! # Exact factorization at the two active coordinates

The determinant is split in the phase polynomial ring. Neither active
coordinate is evaluated in a Laurent ring. All discarded terms carry an
explicit active-coordinate factor with a nonnegative complementary factor.
-/

noncomputable section
namespace Turns.Reversal.ProjectionMoments.Pole.Explicit.Quadratic

open PowerSeries RepeatDegree
variable {R : Type*} [CommRing R]

set_option maxHeartbeats 170000

theorem bound_sum {ι : Type*} {f : ι → PS R} {s : Finset ι}
    (h : ∀ i ∈ s, Bound 0 (f i)) : Bound 0 (∑ i ∈ s, f i) := by
  intro n
  rw [map_sum]
  exact bounded_sum (fun i hi => h i hi n)

namespace admissible
variable {P Q : Double (A R)}

theorem add (h : admissible P) (k : admissible Q) : admissible (P + Q) := by
  refine ⟨h.1.add k.1, fun n => ?_⟩
  rw [map_add,map_add]
  exact (h.2 n).add (k.2 n)

theorem sub (h : admissible P) (k : admissible Q) : admissible (P - Q) := by
  refine ⟨h.1.sub k.1, fun n => ?_⟩
  rw [map_sub,map_sub]
  exact (h.2 n).sub (k.2 n)

theorem mul (h : admissible P) (k : admissible Q) : admissible (P * Q) := by
  refine ⟨h.1.mul k.1, fun n => ?_⟩
  rw [map_mul, coeff_mul]
  exact bound_sum (fun i _ => (h.2 i.1).mul (k.2 i.2))

theorem cst {v : First (A R)} (hv : ∀ n, Bounded (coeff n v) 0) :
    admissible (C v) := by
  refine ⟨Poly.const _, fun n j => ?_⟩
  rw [coeff_transpose,coeff_C]
  split
  · exact hv n
  · rw [map_zero]; exact bounded_zero

theorem phase (j : Fin 3) : admissible (VV j : Double (A R)) := by
  refine cst fun n => ?_
  rw [coeff_C]
  split
  · exact vc j
  · exact bounded_zero

theorem one : admissible (1 : Double (A R)) := by
  rw [← map_one C]
  refine cst fun n => ?_
  rw [coeff_one]
  split
  · exact bounded_one
  · exact bounded_zero

theorem y : admissible (X : Double (A R)) := by
  refine ⟨Poly.X, fun n j => ?_⟩
  rw [coeff_transpose,coeff_X]
  split
  · rw [coeff_one]
    split
    · exact bounded_one
    · exact bounded_zero
  · rw [map_zero]; exact bounded_zero

theorem t : admissible (C X : Double (A R)) := by
  refine cst fun n => ?_
  rw [coeff_X]
  split
  · exact bounded_one
  · exact bounded_zero

end admissible

def liftC : R⟦X⟧ →+* Double (A R) :=
  C.comp (C.comp (scalar R⟦X⟧))

theorem liftC_adm (a : R⟦X⟧) : admissible (liftC a) := by
  refine admissible.cst fun n => ?_
  rw [RingHom.comp_apply, coeff_C]
  split
  · exact cc _
  · exact bounded_zero

def line (a r : R) : Double (A R) :=
  1-liftC (C a)*X*(1+liftC X*C X)+liftC (C r)*C X*X

def slope (a : R) : Double (A R) := liftC (C a)*X

theorem slope_adm (a : R) : admissible (slope a) := (liftC_adm _).mul admissible.y
theorem line_adm (a r : R) : admissible (line a r) :=
  (admissible.one.sub ((slope_adm a).mul
    (admissible.one.add ((liftC_adm _).mul admissible.t)))).add
      (((liftC_adm _).mul admissible.t).mul admissible.y)

theorem embed_front (M B ρ ℓ : R) :
    embed (front M B ρ ℓ) = line (M-B) (ρ*M^2+ℓ) := by
  simp only [embed,front,line,liftC,RingHom.comp_apply,map_sub,map_mul,map_add,map_one,map_X,map_C,map_pow]

theorem front_adm (M B ρ ℓ : R) : admissible (embed (front M B ρ ℓ)) := by
  rw [embed_front]
  exact line_adm _ _

end Turns.Reversal.ProjectionMoments.Pole.Explicit.Quadratic
