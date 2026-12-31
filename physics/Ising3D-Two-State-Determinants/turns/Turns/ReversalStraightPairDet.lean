import Turns.ReversalStraightPairCut
import Turns.ReversalStraightConvSecond

/-! # Degree two on the one-axis restriction -/
noncomputable section
namespace Turns.Reversal.Straight.First.Face.Pair

open PowerSeries ProjectionMoments ProjectionMoments.Pole Pole.Explicit
open Turns.Projection.Jet RepeatDegree Input.Formula
open Turns.Projection.Jet.Face (transpose_CC transpose_CX)

variable {R : Type*} [CommRing R]

def slash (R : Type*) [CommRing R] := (transpose _).comp (core R)

def x₀ (x : R) : PS R := C (const (C x))

def wave : PS R := C (((1-V 0)-2)^2 * W 0)

def A₀ (ℓ q : R) : PS R := X * (x₀ ℓ + (x₀ q * wave - 2*x₀ q))

def B₀ (ℓ q : R) : PS R := X * (x₀ ℓ + 2*x₀ q)

variable (ℓ q : R)

local notation "D" => family 1 0 0 ℓ 0 0 q
local notation "ψ" => φ (A R)

theorem val_zero : val (0:R) = 0 := by simp [val]
theorem val_one : val (1:R) = 1 := by simp [val]

theorem core_rad : core R (scalar ψ (C (C X))) = 0 := by
  rw [core_scal]; simp [Scale.cc,const]

theorem slash_H (i : Fin 3) :
    slash R (H D ψ X (C X) i) =
      if i = 0 then C (L₀ R 0) else 1 := by
  simp only [slash,RingHom.comp_apply,H,Input.Formula.L,Input.w,map_add,map_mul,map_sub,
    scalar_const,family,map_one,map_zero,val_zero,val_one,zero_mul,mul_zero,
    add_zero,sub_zero,core_Y,core_rad,core_V,Turns.Projection.Jet.Face.transpose_X]
  split <;> simp [transpose_CC,L₀]
  ring

set_option maxHeartbeats 900000 in
theorem slash_F (i : Fin 3) :
    slash R (F D ψ X (C X) i) =
      if i = 0 then C (L₀ R 0) + C (A₀ ℓ q)*X else 1 + C (B₀ ℓ q)*X := by
  simp only [slash,RingHom.comp_apply,F,Input.Formula.L,Input.S,Input.w,map_add,map_mul,map_sub,
    scalar_const ψ,family,map_one,map_zero,map_pow,map_ofNat,val_zero,val_one,zero_mul,mul_zero,
    add_zero,core_Y,core_t,core_rad,core_X,core_V,core_W,core_val,
    Turns.Projection.Jet.Face.transpose_X,transpose_CC,transpose_CX]
  split <;> simp [A₀,B₀,L₀,x₀,wave,transpose_CC,map_ofNat] <;> ring

theorem slash_pair (i j : Fin 3) : slash R (pairTerm D ψ X (C X) i j) = 0 := by
  rw [pairTerm,map_mul ψ,scalar_const]
  simp [family,val_zero]

def quad : PS R := -(L₀ R 0 * (B₀ ℓ q)^2 + (A₀ ℓ q * B₀ ℓ q)*2)
def cubic : PS R := -(A₀ ℓ q * (B₀ ℓ q)^2 * 2)

theorem det_eq : transpose _ (core R (graded D)) =
    C (L₀ R 0) + X^2*C (quad ℓ q) + X^3*C (cubic ℓ q) := by
  change slash R (graded D) = _
  simp only [graded,value,delta,map_add,map_mul,map_sub,slash_H,slash_F,slash_pair,
    ite_true,ite_eq_right (by decide : (1 : Fin 3) ≠ 0),
    ite_eq_right (by decide : (2 : Fin 3) ≠ 0),quad,cubic,map_neg,map_pow,map_ofNat]
  ring

theorem safe_two : Safe (2 : PS R) := by
  rw [← one_add_one_eq_two]
  exact Safe.one.add Safe.one

theorem safe_B : Safe (B₀ ℓ q) :=
  Safe.Y.mul ((Safe.c _).add (safe_two.mul (Safe.c _)))

theorem wave_bound : Pole.Bound 1 (wave : PS R) := by
  let f : Input R⟦X⟧ := ⟨0,0,0,0,0,0,0,0⟩
  have hh : f.S 0 = ((1-V 0)-2)^2 * W 0 := by
    simp only [Input.S,Input.w,f,add_zero]
    rfl
  intro n
  rw [wave,coeff_C]
  split
  · rw [← hh]; exact f.S_bound _
  · exact bounded_zero

theorem up {u : PS R} (h : Safe u) : Pole.Bound 1 u :=
  fun n => (h.bound n).mono (by decide)

theorem A_bound : Pole.Bound 1 (A₀ ℓ q) := by
  rw [A₀,mul_comm,mul_comm (x₀ q) wave]
  exact ((up (Safe.c _)).add
    ((wave_bound.mul (Safe.c _).bound).sub (up (safe_two.mul (Safe.c _))))).mul Safe.Y.bound

theorem quad_bound : Pole.Bound 1 (quad ℓ q) := by
  rw [quad,← zero_sub]
  have hz : Pole.Bound 1 (0 : PS R) := by intro n; rw [map_zero]; exact bounded_zero
  exact hz.sub ((up ((safe_L₀ _).mul ((safe_B ℓ q).pow 2))).add
    (((A_bound ℓ q).mul (safe_B ℓ q).bound).mul safe_two.bound))

theorem quad_poly : Pole.Poly (quad ℓ q) := by
  have hb := (safe_B ℓ q).poly
  have ha : Pole.Poly (A₀ ℓ q) := Pole.Poly.X.mul
    ((Pole.Poly.const _).add (((Pole.Poly.const _).mul (Pole.Poly.const _)).sub
      (safe_two.poly.mul (Pole.Poly.const _))))
  rw [quad,← zero_sub]
  exact Pole.Poly.zero.sub (((safe_L₀ _).poly.mul (hb.pow 2)).add
    ((ha.mul hb).mul safe_two.poly))

theorem coefficients :
    constantCoeff (transpose _ (core R (graded D))) = L₀ R 0 ∧
    coeff 1 (transpose _ (core R (graded D))) = 0 ∧
    coeff 2 (transpose _ (core R (graded D))) = quad ℓ q := by
  rw [det_eq]
  simp [coeff_mul_C,coeff_X_pow]

theorem log_simple [Algebra ℚ R] :
    Pole.Poly (output 1 0 (coeff 2 (transpose _ (logOf (core R (graded D))))) * (1-X)) := by
  obtain ⟨h0,h1,h2⟩ := coefficients ℓ q
  have hc : constantCoeff (core R (graded D)) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply,core,twice,sm,coeff_map,
      coeff_zero_eq_constantCoeff_apply,graded_constant,map_one]
  exact second_log_simple hc h0 h1 (by rw [h2]; exact quad_bound ℓ q) (by rw [h2]; exact quad_poly ℓ q)

end Turns.Reversal.Straight.First.Face.Pair
