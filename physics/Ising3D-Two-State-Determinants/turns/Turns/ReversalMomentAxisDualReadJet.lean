import Turns.ReversalMomentAxisDualRead

/-!
# Integral lift of the next single-axis contribution

The degree in τ of the cubic correction is at most one in this chart.
Take the constant phase coefficient only after multiplying by the full
power of the leading root. All three allowed coefficient maps commute
with change of scalars, including the residue map.
-/

noncomputable section
namespace Turns.ReversalMoment.Cone
open PowerSeries
open AddMonoidAlgebra (mapRingHom mapRingHom_single coeff_mapRingHom single)

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Coefficients of the cubic correction in ascending order of τ. -/
def cubicJet (p e g b : R) (v : R⟦X⟧) (u : ℕ) : Inactive R :=
  if u = 0 then -single 0 (C b) * (rootA p e v + single 0 (C (2*p+8*e+4*g)))
  else if u = 1 then single 0 (C (2*p+8*e-2*b^2))
  else 0

def cubicRead (p e g b : R) (v : R⟦X⟧) (u : ℕ) : Inactive R →+ R where
  toFun F := constantCoeff ((F * cubicJet p e g b v u).coeff 0)
  map_zero' := by simp
  map_add' F G := by simp [add_mul]

def cubicRow (p e g b : R) (v : R⟦X⟧) (u n : ℕ) : R :=
  cubicRead p e g b v u (rootA p e v ^ n)

theorem map_cubicJet (ρ : R →+* S) (p e g b : R) (v : R⟦X⟧) (u : ℕ) :
    mapRingHom (ℤ × ℤ) (PowerSeries.map ρ) (cubicJet p e g b v u) =
      cubicJet (ρ p) (ρ e) (ρ g) (ρ b) (PowerSeries.map ρ v) u := by
  unfold cubicJet
  split_ifs <;> simp only [map_mul, mapRingHom_single, map_C, map_neg, map_add,
    map_inactive, map_sub, map_pow, map_ofNat, map_zero]

theorem map_cubicRow (ρ : R →+* S) (p e g b : R) (v : R⟦X⟧) (u n : ℕ) :
    ρ (cubicRow p e g b v u n) =
      cubicRow (ρ p) (ρ e) (ρ g) (ρ b) (PowerSeries.map ρ v) u n := by
  dsimp only [cubicRow,cubicRead,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
  rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_map, ← coeff_mapRingHom,
    map_mul, map_pow, map_cubicJet, map_inactive,coeff_zero_eq_constantCoeff_apply]

theorem cubicRow_two (p e g b : R) (v : R⟦X⟧) (n : ℕ) :
    cubicRow p e g b v 2 n = 0 := by
  simp [cubicRow,cubicRead,cubicJet]

variable {K : Type*} [Field K]

theorem cubicRow_zero (p e g b : K) (v : K⟦X⟧) (n : ℕ) :
    cubicRow p e g b v 0 n = constantCoeff (((rootA p e v)^n * thirdC p e g b v).coeff 0) := rfl

theorem cubicRow_one (p e g b : K) (v : K⟦X⟧) (n : ℕ) :
    cubicRow p e g b v 1 n = constantCoeff (((rootA p e v)^n * thirdB p e b).coeff 0) := rfl

end Turns.ReversalMoment.Cone
