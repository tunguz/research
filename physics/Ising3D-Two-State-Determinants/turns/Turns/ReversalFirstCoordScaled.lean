import Turns.ReversalFirstCoord
import Turns.ReversalFirstCoordTranspose
import Turns.Gauge
import Turns.PrecisionDecay
import Turns.Orders

/-! # Effect of the first-pole changes of coordinates on all walk moments -/

noncomputable section
namespace Turns.ReversalFirst

open Walk Matrix Reversal.FirstCoord

variable {F : Type*} [NormedField F]
def ScaledMatch (A B C : Walk.Mat F) (Q s : F) : Prop :=
  ∀ n : ℕ, 0 < n → Walk.moment (Walk.rule A C (fun _ _ => B)) n / 6 =
    Q * (Pressure.z n : F) * s^n

variable {A B C : Mat F} {Q s : F}

theorem scaled_transpose (hm : ScaledMatch A B C Q s) : ScaledMatch Aᵀ Bᵀ Cᵀ Q s := by
  intro n hn
  rw [Reversal.moment_transpose]
  exact hm n hn

theorem normalize_moment (A B C : Mat F) (u : F) (P : (Mat F)ˣ) (n : ℕ) :
    moment (rule (normalize u P A) (normalize u P C) (fun _ _ => normalize u P B)) n =
    u⁻¹ ^ n * moment (rule A C (fun _ _ => B)) n := by
  rw [← moment_gauge (fun _ => P⁻¹) (rule A C (fun _ _ => B)), ← Rational.moment_scale]
  congr 1
  funext i j
  simp only [mapBlocks,Walk.gauge,inv_inv,rule,Reversal.FirstCoord.normalize]
  split_ifs <;> rfl

theorem scaled_normalize (hm : ScaledMatch A B C Q s) (u : F) (P : (Mat F)ˣ) :
    ScaledMatch (normalize u P A) (normalize u P B) (normalize u P C) Q (s/u) := by
  intro n hn
  rw [normalize_moment, mul_div_assoc, hm n hn, div_eq_mul_inv, mul_pow]
  ring

variable [CharZero F]

theorem scaled_of_match {μ : F} (h : Matches Pressure.coeff μ (rule A C (fun _ _ => B)))
    (s : F) : ScaledMatch (s • A) (s • B) (s • C) (-2 / μ) s := by
  intro n hn
  have hm := Precision.match_moment h hn
  have hu := Precision.match_ne_zero h
  have he : rule (s • A) (s • C) (fun _ _ => s • B) =
      mapBlocks (s * ·) (rule A C (fun _ _ => B)) := by rw [map_rule]; rfl
  rw [he, Rational.moment_scale]
  field_simp
  linear_combination -(s^n) * hm

theorem ScaledMatch.two (h : ScaledMatch A B C Q s) : (C ^ 2).trace = 0 := by
  have hz : Pressure.z 2 = 0 := by
    apply Int.cast_injective (α := ℚ)
    rw [Pressure.z_cast, Pressure.coeff_two]
    norm_num
  have hm := h 2 (by decide)
  rw [moment_two,hz,Int.cast_zero,mul_zero,zero_mul] at hm
  simpa using hm

omit [CharZero F] in
theorem ScaledMatch.four (h : ScaledMatch A B C Q s) (hQ : Q ≠ 0) (hs : s ≠ 0) :
    moment (rule A C (fun _ _ => B)) 4 ≠ 0 := by
  have hz : Pressure.z 4 = 1 := by
    apply Int.cast_injective (α := ℚ)
    rw [Pressure.z_cast, Pressure.coeff_four]
    norm_num
  intro he
  have hm := h 4 (by decide)
  rw [he,hz,Int.cast_one,mul_one,zero_div] at hm
  exact mul_ne_zero hQ (pow_ne_zero _ hs) hm.symm

end Turns.ReversalFirst
