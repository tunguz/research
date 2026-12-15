import EvansPolarFrame
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Polar disks with coordinates (τ, ψ_pole, X, Y, y). Here
X + iY = √(1−μ²) exp(iφ), and ψ_pole = ψ + σ φ/2, σ = ±1.
The polar quadratic form is regular at the disk center. -/
open Set
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 8192
noncomputable section
namespace PC3461.Evans.Symbol.Polar

abbrev Coord := Idx → ℝ
def radius (x : Coord) := x 2 ^ 2 + x 3 ^ 2
def disk : Set Coord := {x | 0 < x 4 ∧ radius x < 1}
def lat (σ : ℝ) (x : Coord) := σ * Real.sqrt (1-radius x)
def az (x v : Coord) := x 2 * v 3 - x 3 * v 2
def north (σ : ℝ) (x v : Coord) := -(x 2 * v 2 + x 3 * v 3) / lat σ x
def scale (x : Coord) := x 4/(x 4+7/5)

def diskField (u : ℝ) (Q : ℝ → Fin 10 → ℝ) (σ : ℝ) (x v : Coord) :=
  (Real.exp (u*x 0) * (x 4+7/5)) *
      shape (Q (x 4)) (lat σ x) (scale x*v 0)
        (Geometry.cross (scale x) / fibre (scale x) * v 0 + v 1 -
          az x v / (2*(σ + lat σ x)))
        (north σ x v) (az x v) (v 2^2 + v 3^2 + north σ x v ^ 2)

theorem disk_open : IsOpen disk := by
  exact (isOpen_lt continuous_const (continuous_apply (4:Idx))).inter
    (isOpen_lt (show Continuous radius by unfold radius; fun_prop) continuous_const)

variable {σ : ℝ} (hσ : σ^2 = 1) {x : Coord} (hx : x ∈ disk)
include hσ hx

theorem lat_sq : lat σ x ^ 2 = 1 - radius x := by
  rw [lat,mul_pow,hσ,one_mul,Real.sq_sqrt (sub_nonneg.mpr hx.2.le)]

theorem lat_ne : lat σ x ≠ 0 := by
  have hp : 0 < lat σ x ^ 2 := (lat_sq hσ hx).symm ▸ sub_pos.mpr hx.2
  exact fun h => by simp [h] at hp

omit hx in
theorem pole_ne : σ + lat σ x ≠ 0 := by
  have h : σ ≠ 0 := fun h => by simp [h] at hσ
  rw [lat,← mul_one_add]
  exact mul_ne_zero h (by positivity)

omit hx hσ in
theorem smooth_lat (σ : ℝ) : ContDiffOn ℝ ∞ (lat σ) disk := by
  have h : ContDiffOn ℝ ∞ (fun x => 1-radius x) disk := by unfold radius; fun_prop
  exact contDiffOn_const.mul (h.sqrt (fun _ hx => (sub_pos.mpr hx.2).ne'))

omit hx in
theorem axis_smooth (u : ℝ) {Q : ℝ → Fin 10 → ℝ} (hQ : ContDiffOn ℝ ∞ Q (Ioi 0))
    (v : Coord) :
    ContDiffOn ℝ ∞ (fun x => diskField u Q σ x v) disk := by
  have ht : ContDiffOn ℝ ∞ scale disk := by
    apply ContDiffOn.div (by fun_prop : ContDiffOn ℝ ∞ (fun x : Coord => x 4) disk)
      (by fun_prop : ContDiffOn ℝ ∞ (fun x : Coord => x 4+7/5) disk)
    exact fun _ h => by have := h.1; positivity
  have hf : ContDiffOn ℝ ∞ (fun x => Geometry.cross (scale x)/fibre (scale x)) disk := by
    apply ContDiffOn.div
    · unfold Geometry.cross; fun_prop
    · unfold fibre; fun_prop
    · intro _ _; unfold fibre; positivity
  have hm := smooth_lat σ
  have hn : ContDiffOn ℝ ∞ (fun x => north σ x v) disk :=
    ContDiffOn.div (by fun_prop) hm (fun _ h => lat_ne hσ h)
  have hd : ContDiffOn ℝ ∞ (fun x => az x v / (2*(σ+lat σ x))) disk := by
    apply ContDiffOn.div
    · unfold az; fun_prop
    · fun_prop
    · exact fun _ _ => mul_ne_zero two_ne_zero (pole_ne hσ)
  have hq (i : Fin 10) : ContDiffOn ℝ ∞ (fun x => Q (x 4) i) disk :=
    (contDiffOn_pi.mp hQ i).comp (contDiffOn_apply ℝ (fun _ => ℝ) 4 disk) (fun _ h => h.1)
  have ha : ContDiffOn ℝ ∞ (fun x => az x v) disk := by unfold az; fun_prop
  have hA := ht.mul (contDiffOn_const (c := v 0))
  have hB := ((hf.mul (contDiffOn_const (c := v 0))).add
    (contDiffOn_const (c := v 1))).sub hd
  have hR := (contDiffOn_const (c := v 2^2 + v 3^2)).add (hn.pow 2)
  have hp : ContDiffOn ℝ ∞ (fun x : Coord => Real.exp (u*x 0) * (x 4+7/5)) disk := by fun_prop
  have hw : ContDiffOn ℝ ∞ (fun x => (3*lat σ x^2-1)/2) disk := by fun_prop
  exact hp.mul (((hw.mul (((((hq 0).mul (hA.pow 2)).add
    (((contDiffOn_const.mul (hq 1)).mul hA).mul hB)).add
      ((hq 4).mul (hB.pow 2))).add ((hq 7).mul hR))).add
    ((contDiffOn_const.mul hm).mul ((((((hq 2).mul hA).mul hn).add
       (((hq 3).mul hA).mul ha)).add (((hq 5).mul hB).mul hn)).add
       (((hq 6).mul hB).mul ha)))).add
    (contDiffOn_const.mul (((hq 8).mul ((hn.pow 2).sub (ha.pow 2))).add
      (((contDiffOn_const.mul (hq 9)).mul hn).mul ha))))

#print axioms disk_open
#print axioms axis_smooth
end PC3461.Evans.Symbol.Polar
