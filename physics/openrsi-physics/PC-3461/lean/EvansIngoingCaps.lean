import EvansIngoingPolar

/-! The background in the same two polar disks. Its quadratic form
at the center has a nonsingular matrix including at y=0. -/
open Set Matrix
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section
namespace PC3461.Evans.Future
open Symbol
open Symbol.Polar (lat north az pushed)

def capMetric (σ : ℝ) (x v : Coord) : ℝ :=
  -redshift (x 4) * x 4 ^ 2 * v 0 ^ 2 +
  2*(redshift (x 4) * speed (x 4)) * v 0 * v 4 +
  size (x 4) * fibrePart σ x v ^ 2 +
  X (x 4)/4 * (v 2^2 + v 3^2 + north σ x v ^ 2)

theorem form_quadratic (y m d : ℝ) (v : Coord) :
    v ⬝ᵥ (form y m d 0 *ᵥ v) =
    -redshift y * y^2 * v 0^2 + 2*d*v 0*v 4 +
    size y * (twist y*v 0 + v 1 + m/2*v 3)^2 +
    X y / 4 * (v 2^2/(1-m^2) + (1-m^2)*v 3^2) := by
  norm_num [form,Idx,mulVec,dotProduct,Fin.sum_univ_succ,div_eq_mul_inv]
  ring

theorem capMetric_agrees {σ : ℝ} (hσ : σ^2 = 1)
    {x : Coord} (hx : x ∈ cap) (hr : 0 < Polar.radius x) (v : Coord) (φ : ℝ) :
    capMetric σ x v =
      pushed σ x v ⬝ᵥ (advancedMetric (poleChart σ x φ) *ᵥ pushed σ x v) := by
  have h : 1 - lat σ x ^ 2 = Polar.radius x := by
    have hh : lat σ x ^ 2 = 1-Polar.radius x :=
      Polar.lat_sq (x := unitSlice x) hσ (unitSlice_mem hx)
    rw [hh]; ring
  have hb : twist (x 4)*v 0 + (v 1 - σ/2*(az x v/Polar.radius x)) +
      lat σ x / 2 * (az x v/Polar.radius x) = fibrePart σ x v :=
    Polar.bundle (x := unitSlice x) hσ (unitSlice_mem hx) hr v (twist (x 4)*v 0)
  have hR : north σ x v ^ 2 / Polar.radius x +
      Polar.radius x * (az x v / Polar.radius x)^2 = v 2 ^ 2 + v 3 ^ 2 + north σ x v ^ 2 :=
    Polar.base_round (x := unitSlice x) hσ (unitSlice_mem hx) hr v
  have hv : pushed σ x v = ![v 0,v 1 - σ/2*(az x v /Polar.radius x),north σ x v,
      az x v/Polar.radius x,v 4] := by funext i; fin_cases i <;> rfl
  rw [advancedMetric,form_quadratic,hv]
  simp only [poleChart,Matrix.cons_val_zero,Matrix.cons_val,h,hb,hR]
  rfl

theorem capMetric_smooth {σ : ℝ} (hσ : σ^2 = 1) (v : Coord) :
    ContDiffOn ℝ ∞ (fun x => capMetric σ x v) cap := by
  have he (k : Idx) := contDiffOn_apply ℝ (fun _ => ℝ) (n := ∞) k cap
  have hr : MapsTo (fun x => x 4) cap (Ioi (-1:ℝ)) :=
    fun _ hx => lt_of_lt_of_le (by norm_num) hx.1.1
  have hx := X_smooth.comp_contDiffOn (he 4)
  have hs := speed_smooth.comp (he 4) hr
  have hf := twist_smooth.comp_contDiffOn (he 4)
  have hz : ContDiffOn ℝ ∞ (fun x => size (x 4)) cap :=
    (D_smooth.comp_contDiffOn (he 4)).div hx (fun _ h => (X_pos (hr h)).ne')
  have hd : ContDiffOn ℝ ∞ (fun x => redshift (x 4)) cap :=
    (A_smooth.comp_contDiffOn (he 4)).div (contDiffOn_const.mul (D_smooth.comp_contDiffOn (he 4)))
      (fun _ _ => (mul_pos (by norm_num) (D_pos _)).ne')
  have hm : ContDiffOn ℝ ∞ (lat σ) cap := by
    have h : ContDiffOn ℝ ∞ (fun x => 1-Polar.radius x) cap := by unfold Polar.radius; fun_prop
    exact contDiffOn_const.mul (h.sqrt (fun _ ht => (sub_pos.mpr ht.2).ne'))
  have hn : ContDiffOn ℝ ∞ (fun x => north σ x v) cap :=
    ContDiffOn.div (by fun_prop) hm (fun x h => Polar.lat_ne (x := unitSlice x) hσ (unitSlice_mem h))
  have hA : ContDiffOn ℝ ∞ (fun x => az x v / (2*(σ+lat σ x))) cap := by
    apply ContDiffOn.div
    · unfold Polar.az; fun_prop
    · fun_prop
    · exact fun _ _ => mul_ne_zero two_ne_zero (Polar.pole_ne hσ)
  have hB : ContDiffOn ℝ ∞ (fun x => fibrePart σ x v) cap :=
    ((hf.mul contDiffOn_const).add contDiffOn_const).sub hA
  unfold capMetric
  fun_prop

theorem capMetric_center (σ : ℝ) {x : Coord} (hx : x ∈ cap) (hr : Polar.radius x = 0) :
    ∃ M : Square, IsUnit M ∧ ∀ v, capMetric σ x v = v ⬝ᵥ (M *ᵥ v) := by
  let p : Coord := ![x 0,x 1,0,x 3,x 4]
  have hy : -1 < x 4 := lt_of_lt_of_le (by norm_num) hx.1.1
  have hp : p ∈ patch := ⟨hy,by change (0:ℝ) ∈ Ioo (-1:ℝ) 1; constructor <;> norm_num⟩
  refine ⟨advancedMetric p,advanced_unit hp,fun v => ?_⟩
  unfold Polar.radius at hr
  have h₂ : x 2 = 0 := by nlinarith [sq_nonneg (x 3)]
  have h₃ : x 3 = 0 := by nlinarith [sq_nonneg (x 2)]
  rw [advancedMetric,form_quadratic]
  simp [capMetric,fibrePart,Polar.az,Polar.north,p,h₂,h₃]

theorem polar_background : PolarFuture kerrChart := by
  refine ⟨advancedMetric, fun i j => (metric_smooth i j).mono collar_subset, ?_, ?_⟩
  · intro x hx hy
    exact pullback_kerr (⟨lo,le_rfl,bracket.2.le⟩ : Rate)
      (show x ∈ chartInterior from ⟨hy,hx.2⟩)
  exact fun σ hσ => ⟨capMetric σ,capMetric_smooth hσ,
    fun _ hx hr => capMetric_agrees hσ hx hr⟩

#print axioms capMetric_center
#print axioms polar_background
end PC3461.Evans.Future
