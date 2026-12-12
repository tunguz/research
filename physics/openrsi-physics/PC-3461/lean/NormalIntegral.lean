import NormalPost

/- Continuous paths on a compact time interval. Integration from
zero is a bounded linear operator and respects time rescaling. -/
open Set Filter Topology MeasureTheory
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1550000
noncomputable section
namespace PC3461.Geodesic

abbrev Clock := unitInterval
abbrev Path (E : Type*) [TopologicalSpace E] := C(Clock,E)
def clip : ℝ → Clock := projIcc 0 1 zero_le_one
theorem clip_cont : Continuous clip := continuous_projIcc
@[simp] theorem clip_val (t : Clock) : clip t=t := by simp [clip]
theorem val_clip {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : (clip t : ℝ)=t := by
  exact congrArg Subtype.val (clip_val ⟨t,ht⟩)

variable {E : Type*} [NormedAddCommGroup E]

def sample (u : Path E) (x : ℝ) := u (clip x)
theorem sample_cont (u : Path E) : Continuous (sample u) := u.continuous.comp clip_cont
@[simp] theorem sample_val (u : Path E) (t : Clock) : sample u t=u t := by simp [sample]

def rescale (s : Clock) (u : Path E) : Path E :=
  ⟨fun t => u (s*t),u.continuous.comp (continuous_const.mul continuous_id)⟩

theorem rescale_le (s : Clock) (u : Path E) : ‖rescale s u‖ ≤ ‖u‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg u)).mpr (fun t => u.norm_coe_le_norm (s*t))

variable [NormedSpace ℝ E] [CompleteSpace E]

def prim (u : Path E) (t : ℝ) := ∫ y in (0:ℝ)..t, sample u y

theorem prim_D (u : Path E) (t : ℝ) : HasDerivAt (prim u) (sample u t) t :=
  intervalIntegral.integral_hasDerivAt_right
    ((sample_cont u).intervalIntegrable _ _) (sample_cont u).stronglyMeasurable.stronglyMeasurableAtFilter
    (sample_cont u).continuousAt

def primitive : Path E →ₗ[ℝ] Path E where
  toFun u := ⟨fun t => prim u t,
    (continuous_iff_continuousAt.mpr (fun t => (prim_D u t).continuousAt)).comp continuous_subtype_val⟩
  map_add' := by
    intro u v
    apply ContinuousMap.ext
    intro t
    exact intervalIntegral.integral_add ((sample_cont u).intervalIntegrable _ _)
      ((sample_cont v).intervalIntegrable _ _)
  map_smul' := by
    intro c u
    apply ContinuousMap.ext
    intro t
    exact intervalIntegral.integral_smul c (sample u)

def J : Path E →L[ℝ] Path E :=
  LinearMap.mkContinuous (E:=Path E) (F:=Path E) (σ:=RingHom.id ℝ) primitive 1
    (fun u => by
      rw [one_mul,ContinuousMap.norm_le _ (norm_nonneg u)]
      intro t
      have h := intervalIntegral.norm_integral_le_of_norm_le_const
        (f:=sample u) (a:=0) (b:=t) (C:=‖u‖) (fun x _ => u.norm_coe_le_norm _)
      rw [sub_zero,abs_of_nonneg t.property.1] at h
      exact h.trans (mul_le_of_le_one_right (norm_nonneg _) t.property.2))

theorem J_val (u : Path E) (t : Clock) : J u t=prim u t := rfl
@[simp] theorem J_zero (u : Path E) : J u 0=0 := by simp [J_val,prim]
theorem J_const (x : E) (t : Clock) : J (ContinuousMap.const Clock x) t = (t:ℝ) • x := by
  rw [J_val,prim]
  simp [sample]

theorem J_D (u : Path E) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivWithinAt (sample (J u)) (sample u t) (Icc (0:ℝ) 1) t := by
  have e : EqOn (sample (J u)) (prim u) (Icc (0:ℝ) 1) := by
    intro y hy
    rw [sample,J_val,val_clip hy]
  exact (prim_D u t).hasDerivWithinAt.congr e (e ht)

theorem J_scale (u : Path E) (s t : Clock) : (s:ℝ) • J (rescale s u) t = J u (s*t) := by
  have e : ∫ y in (0:ℝ)..(t:ℝ), sample (rescale s u) y =
      ∫ y in (0:ℝ)..(t:ℝ), sample u (s*y) := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le t.property.1] at hy
    let z : Clock := ⟨y,hy.1,hy.2.trans t.property.2⟩
    change sample (rescale s u) z = sample u ((s*z:Clock):ℝ)
    rw [sample_val,sample_val]
    rfl
  rw [J_val,J_val,prim,prim,e,intervalIntegral.smul_integral_comp_mul_left,mul_zero]
  rfl

#print axioms rescale_le
#print axioms prim_D
#print axioms J_D
#print axioms J_scale
end PC3461.Geodesic
end
