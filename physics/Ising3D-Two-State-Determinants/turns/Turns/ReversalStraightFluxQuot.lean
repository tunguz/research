import Turns.ReversalStraightFluxRing
import Turns.ReversalStraightFluxVanish
noncomputable section
namespace Turns.Reversal.Straight.Infinity.Jet
open scoped LaurentPolynomial
open Filter Finset MvPolynomial
variable {K : Type*} [CommRing K]

namespace Flux
variable {m : ℕ} {x : Fin 3 → Ring K}

set_option maxHeartbeats 900000


abbrev qtype {R : Type*} [CommRing R] (I : Ideal R) := R ⧸ I

abbrev Realm (m : ℕ) (x : Fin 3 → Ring K) := qtype (R:=Free K) (invisible m x)

abbrev down (m : ℕ) (x : Fin 3 → Ring K) : Free K →+* Realm m x :=
  Ideal.Quotient.mk (R:=Free K) (invisible m x)

theorem transfer {f g : Free K} (h : down m x f = down m x g) (d : Exp) (n : ℕ) :
    ∀ᶠ N in atTop, frontCoeff m d n (readAt x N f) = frontCoeff m d n (readAt x N g) := by
  have hh : f - g ∈ invisible m x := (Ideal.Quotient.eq (R:=Free K) (I := invisible m x)).mp h
  filter_upwards [hh d n 1] with N hN
  rw [mul_one,map_sub,frontCoeff_sub,sub_eq_zero] at hN
  exact hN

theorem inverse (h : ∀ j, High m 1 (x j)) (j : Fin 3) :
    (1 - down m x (C (x j))) * down m x (X j) = 1 := by
  rw [← map_one (down m x),← map_sub,← map_mul]
  apply (Ideal.Quotient.eq (R:=Free K) (I := invisible m x)).mpr
  intro d n f
  obtain ⟨b,hb⟩ := bounded_read h f
  filter_upwards [eventually_ge_atTop
    (4 * ∑ i, d i + 2 * d 5 + 1 + (-b).toNat)] with N hN
  rw [map_mul,map_sub,map_mul,map_sub,map_one,readAt_C,readAt_X,geom,mul_neg_geom_sum,
    sub_sub_cancel_left]
  apply frontCoeff_high
  exact (((h j).pow N).neg.mul (hb N)).mono (by omega)

end Flux

end Turns.Reversal.Straight.Infinity.Jet
