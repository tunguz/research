import Turns.ReversalStraightFluxFactor

/-! # Base change for the determinant identity at infinity -/

noncomputable section
namespace Turns.Reversal.Straight.Infinity.Jet
namespace Flux
open Tensor
variable {R S : Type*} [CommRing R] [CommRing S]

variable (φ : S →+* R)

def state (s : State S) : State R :=
  ⟨φ s.ρ, φ s.a, φ s.p, φ s.E, φ s.q, φ s.B, φ s.ℓ, φ s.T, φ s.r, φ s.d, φ s.e, φ s.c⟩

def site (i : Site S) : Site R :=
  ⟨i.active, φ i.w, φ i.W, φ i.z, φ i.u⟩

variable (s : State S) (i j : Site S)

private theorem map_diag :
    φ (Adjust.diag s i) = Adjust.diag (state φ s) (site φ i) := by
  cases ha : i.active <;>
    simp only [Adjust.diag,H,phase,excess,state,site,ha,Bool.false_eq_true,↓reduceIte,
      map_add,map_mul,map_sub,map_one,map_neg,map_ofNat,map_pow]

private theorem map_turn :
    φ (Tensor.U s i) = Tensor.U (state φ s) (site φ i) := by
  cases ha : i.active <;>
    simp only [Tensor.U,phase,excess,state,site,ha,Bool.false_eq_true,↓reduceIte,
      map_add,map_mul,map_sub,map_neg,map_ofNat,map_pow]

private theorem map_pair :
    φ (Adjust.pair s i j) = Adjust.pair (state φ s) (site φ i) (site φ j) := by
  cases ha : i.active <;> cases hb : j.active <;>
    simp only [Adjust.pair,Adjust.mixed,cross,state,site,ha,hb,Bool.false_eq_true,↓reduceIte,
      map_add,map_mul,map_sub,map_neg,map_one,map_ofNat,map_pow]

theorem map_adjusted (a : Fin 3 → Site S) : φ (Adjust.det s (a 0) (a 1) (a 2)) =
    Adjust.det (state φ s) (site φ (a 0)) (site φ (a 1)) (site φ (a 2)) := by
  simp only [Adjust.det,tri,map_add,map_sub,map_mul,map_ofNat,map_diag,map_turn,map_pair]

theorem map_raw (a : Fin 3 → Site S) (Y : S) :
    φ (det s a Y) = det (state φ s) (fun j => site φ (a j)) (φ Y) := by
  simp only [det,tri,rawH,rawF,rawPair,phase,state,site,map_mul,map_pow,map_add,map_one,
    map_neg,map_sub,map_ofNat]

end Flux

end Turns.Reversal.Straight.Infinity.Jet
