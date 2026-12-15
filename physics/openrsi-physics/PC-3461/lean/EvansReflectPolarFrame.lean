import EvansReflect
import EvansPolarChange

/-! Polar charts on the doubled conformal collar, including both axes.
The spatial shape uses the same two polar disks as the physical field.
The last coordinate is ρ here, and the last velocity is dρ. -/
open Matrix Set
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
namespace PC3461.Evans.Reflect
open Symbol.Polar

def patch : Set Coord := {x | x 4 ∈ collar ∧ Symbol.Polar.radius x < 1}

def vertical (σ : ℝ) (x v : Coord) :=
  Geometry.cross (t (x 4)) / fibre (t (x 4)) * v 0 + v 1 - az x v / (2*(σ + lat σ x))

def roundBase (σ : ℝ) (x v : Coord) := v 2^2 + v 3^2 + north σ x v ^ 2

def polarBase (σ : ℝ) (x v : Coord) :=
  -timeCoeff (t (x 4)) * (t (x 4)*v 0)^2 + fibre (t (x 4)) * vertical σ x v ^ 2 +
    roundBase σ x v / 4 + normal (x 4) * v 4 ^ 2

def polarCoeff (s : Rate) (a : Amplitude) (σ : ℝ) (x v : Coord) :=
  -Real.exp (w s*x 0) * shape (modes s a (x 4)) (lat σ x) (t (x 4)*v 0)
    (vertical σ x v) (north σ x v) (az x v) (roundBase σ x v)

def polarExtension (s : Rate) (a : Amplitude) (ε σ : ℝ) (x v : Coord) :=
  polarBase σ x v + ε * (x 4)^4 * polarCoeff s a σ x v

theorem patch_open : IsOpen patch :=
  (isOpen_Ioo.preimage (continuous_apply (4:Symbol.Idx))).inter
    (isOpen_lt (show Continuous Symbol.Polar.radius by unfold Symbol.Polar.radius; fun_prop)
      continuous_const)

theorem lat_smooth (σ : ℝ) : ContDiffOn ℝ ∞ (lat σ) patch := by
  have h : ContDiffOn ℝ ∞ (fun x => 1 - Symbol.Polar.radius x) patch :=
    by unfold Symbol.Polar.radius; fun_prop
  exact contDiffOn_const.mul (h.sqrt (fun _ hx => (sub_pos.mpr hx.2).ne'))

theorem lat_sq_patch {σ : ℝ} (hσ : σ^2 = 1) {x : Coord} (hx : x ∈ patch) :
    lat σ x ^ 2 = 1 - Symbol.Polar.radius x := by
  rw [lat,mul_pow,hσ,one_mul,Real.sq_sqrt (sub_nonneg.mpr hx.2.le)]

variable {σ : ℝ} (hσ : σ^2 = 1) (v : Coord)

theorem smooth_t : ContDiffOn ℝ ∞ (fun x : Coord => t (x 4)) patch := by unfold t; fun_prop

theorem smooth_fibre : ContDiffOn ℝ ∞ (fun x : Coord => fibre (t (x 4))) patch :=
  by unfold fibre t; fun_prop

include hσ

theorem north_smooth : ContDiffOn ℝ ∞ (fun x => north σ x v) patch := by
  refine ContDiffOn.div (by fun_prop) (lat_smooth σ) (fun x hx => ?_)
  have h : 0 < lat σ x ^ 2 := (lat_sq_patch hσ hx).symm ▸ sub_pos.mpr hx.2
  exact fun he => by simp [he] at h

theorem vertical_smooth : ContDiffOn ℝ ∞ (fun x => vertical σ x v) patch := by
  have ht := smooth_t
  have hm := lat_smooth σ
  have hf : ContDiffOn ℝ ∞ (fun x : Coord => Geometry.cross (t (x 4))/fibre (t (x 4))) patch :=
    ContDiffOn.div (by unfold Geometry.cross; fun_prop) smooth_fibre
      (fun _ _ => by unfold fibre; positivity)
  exact ((hf.mul contDiffOn_const).add contDiffOn_const).sub
    (ContDiffOn.div (by unfold az; fun_prop) (by fun_prop)
      (fun _ _ => mul_ne_zero two_ne_zero (pole_ne hσ)))

theorem polarBase_smooth : ContDiffOn ℝ ∞ (fun x => polarBase σ x v) patch := by
  have ht := smooth_t
  have hf := smooth_fibre
  have hv := vertical_smooth hσ v
  have hn := north_smooth hσ v
  have hr : ContDiffOn ℝ ∞ (fun x : Coord => normal (x 4)) patch :=
    smooth_normal.comp (contDiffOn_apply ℝ (fun _ => ℝ) 4 patch) (fun _ h => h.1)
  have hc : ContDiffOn ℝ ∞ (fun x : Coord => timeCoeff (t (x 4))) patch :=
    ContDiffOn.div (by unfold lapseRatio; fun_prop) (by fun_prop)
      (fun _ _ => by unfold fibre; positivity)
  unfold polarBase roundBase
  fun_prop

theorem polarCoeff_smooth (s : Rate) (a : Amplitude) :
    ContDiffOn ℝ ∞ (fun x => polarCoeff s a σ x v) patch := by
  have ht := smooth_t
  have hm := lat_smooth σ
  have hv := vertical_smooth hσ v
  have hn := north_smooth hσ v
  have hq (l : Fin 10) : ContDiffOn ℝ ∞ (fun x : Coord => modes s a (x 4) l) patch :=
    (contDiffOn_pi.mp (smooth_modes s a) l).comp (contDiffOn_apply ℝ (fun _ => ℝ) 4 patch)
      (fun _ hx => hx.1)
  unfold polarCoeff shape roundBase az
  fun_prop

theorem polarExtension_smooth (s : Rate) (a : Amplitude) (ε : ℝ) :
    ContDiffOn ℝ ∞ (fun x => polarExtension s a ε σ x v) patch :=
  (polarBase_smooth hσ v).add (ContDiffOn.mul (by fun_prop) (polarCoeff_smooth hσ v s a))

#print axioms polarCoeff_smooth
#print axioms polarExtension_smooth
end PC3461.Evans.Reflect
