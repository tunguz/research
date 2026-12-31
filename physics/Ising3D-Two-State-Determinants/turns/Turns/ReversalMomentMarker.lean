import Turns.ReversalMomentRows
import Turns.ReversalMomentChart

/-!
# The marker for the normalized last pole

All seven small parameters are multiples of a single nonzero marker
with integral ratios. Including three among the possible choices covers
the origin as well. The factor 1/2 is a unit of the valuation ring.
-/
noncomputable section
namespace Turns.ReversalMoment
open Reversal.Poles LastPole.Tensor Polynomial

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

/-- The coordinates at the center are r=1/2 and j=q=p=e=g=b=0. -/
def Centered {Y : Pt K} (M : Marker Y) : Prop :=
  M.t ≠ 0 ∧ ∃ h x j q p e g b : integers K, 2*h = 1 ∧
    M.y = point ((1-X*C x)*C h) (X*C j) (X*C q) (X*C p) (X*C e) (X*C g) (X*C b)

private theorem map_point {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (r j q p e g b : R) :
    (fun i => φ (point r j q p e g b i)) =
      point (φ r) (φ j) (φ q) (φ p) (φ e) (φ g) (φ b) := by
  funext i
  fin_cases i <;> simp [point, map_ofNat]

private theorem divide_marker {t a : K} (ht : t ≠ 0) (ha : ‖a‖ ≤ ‖t‖) :
    ∃ x : integers K, t * (x : K) = a :=
  ⟨⟨a/t, show ‖a/t‖ ≤ 1 by rw [norm_div, div_le_one (norm_pos_iff.mpr ht)]; exact ha⟩,
    mul_div_cancel₀ a ht⟩

theorem marker [CharZero K] {r j q p e g b : K} (h3 : ‖(3:K)‖ < 1)
    (hs : Small r j q p e g b) :
    ∃ M : Marker (point r j q p e g b), Centered M := by
  classical
  obtain ⟨hx,hj,hq,hp,he,hg,hb⟩ := hs
  let A : Finset K := {1-2*r,j,q,p,e,g,b,3}
  obtain ⟨t,ht,hm⟩ := Finset.exists_max_image A norm ⟨3, by simp [A]⟩
  have ht₀ : t ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le
    (norm_pos_iff.mpr (by norm_num : (3:K) ≠ 0)) (hm 3 (by simp [A])))
  have ht₁ : ‖t‖ < 1 := by
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  obtain ⟨x',hx'⟩ := divide_marker ht₀ (hm (1-2*r) (by simp [A]))
  obtain ⟨j',hj'⟩ := divide_marker ht₀ (hm j (by simp [A]))
  obtain ⟨q',hq'⟩ := divide_marker ht₀ (hm q (by simp [A]))
  obtain ⟨p',hp'⟩ := divide_marker ht₀ (hm p (by simp [A]))
  obtain ⟨e',he'⟩ := divide_marker ht₀ (hm e (by simp [A]))
  obtain ⟨g',hg'⟩ := divide_marker ht₀ (hm g (by simp [A]))
  obtain ⟨b',hb'⟩ := divide_marker ht₀ (hm b (by simp [A]))
  have hn : residue (2 : integers K) ≠ 0 := by
    let _ := residue_char h3
    rw [← Nat.cast_ofNat, map_natCast, Ne, CharP.cast_eq_zero_iff]
    decide
  obtain ⟨h,hh⟩ := ((unit_iff_norm_one _).mpr (norm_unit _ hn)).exists_right_inv
  let φ := Polynomial.eval₂RingHom (integers K).subtype t
  have hline (a : integers K) : φ (X*C a) = t * (a : K) := by simp [φ]; rw [mul_comm]
  have hh' : 2 * (h : K) = 1 := by
    rw [← ValuationSubring.subtype_apply, ← map_ofNat (integers K).subtype 2, ← map_mul, hh, map_one]
  have hr : φ ((1-X*C x')*C h) = r := by
    rw [map_mul, map_sub, map_one, hline x', hx', sub_sub_cancel]
    have hconst : φ (C h) = (h : K) := by simp [φ]
    rw [hconst, mul_right_comm, hh', one_mul]
  let y := point ((1-X*C x')*C h) (X*C j') (X*C q') (X*C p') (X*C e') (X*C g') (X*C b')
  have hY : (fun i => φ (y i)) = point r j q p e g b := by
    rw [show y = _ from rfl, map_point, hr]
    simp only [hline, hj', hq', hp', he', hg', hb']
  exact ⟨⟨t,ht₁,y,congrFun hY⟩, ht₀, h, x', j', q', p', e', g', b', hh, rfl⟩

end Turns.ReversalMoment
