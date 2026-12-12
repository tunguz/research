import NormalIntegral

/- Initial tangent and continuous acceleration determine a path and
its velocity by two bounded integrations. Time rescaling contracts
the product ball in this space. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1550000
noncomputable section
namespace PC3461.Geodesic
open PC3461.Action

abbrev Stage := T × Path T

def mergeL : (Path T × Path T) →ₗ[ℝ] Path (T × T) where
  toFun x := x.1.prodMk x.2
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def merge : (Path T × Path T) →L[ℝ] Path (T × T) :=
  LinearMap.mkContinuous (E:=Path T × Path T) (F:=Path (T × T)) (σ:=RingHom.id ℝ) mergeL 1
    (fun x => by
      rw [one_mul,ContinuousMap.norm_le _ (norm_nonneg x)]
      intro t
      change ‖(x.1 t,x.2 t)‖ ≤ _
      rw [Prod.norm_def,Prod.norm_def]
      exact max_le_max (x.1.norm_coe_le_norm _) (x.2.norm_coe_le_norm _))

def speed : Stage →L[ℝ] Path T :=
  ((ContinuousLinearMap.const ℝ Clock).comp (ContinuousLinearMap.fst ℝ T (Path T)))+
    (J.comp (ContinuousLinearMap.snd ℝ T (Path T)))
def position : Stage →L[ℝ] Path T := J.comp speed
def state : Stage →L[ℝ] Path (T × T) := merge.comp (position.prod speed)
def endpoint : Stage →L[ℝ] T := (ContinuousMap.evalCLM ℝ (1:Clock)).comp position

theorem speed_eq (x : Stage) (t : Clock) : speed x t=x.1+J x.2 t := rfl
theorem position_eq (x : Stage) (t : Clock) : position x t=J (speed x) t := rfl
theorem state_eq (x : Stage) (t : Clock) : state x t=(position x t,speed x t) := rfl
theorem endpoint_eq (x : Stage) : endpoint x=position x 1 := rfl

theorem straight (v : T) : endpoint (v,0)=v := by
  have h : speed (v,0)=ContinuousMap.const Clock v := by apply ContinuousMap.ext; intro t; rw [speed_eq]; simp
  rw [endpoint_eq,position_eq,h,J_const]
  simp

def scale (s : Clock) (x : Stage) : Stage :=
  ((s:ℝ) • x.1, ((s:ℝ)^2) • rescale s x.2)

theorem scale_le (s : Clock) (x : Stage) : ‖scale s x‖ ≤ ‖x‖ := by
  rw [Prod.norm_def (scale s x),Prod.norm_def x]
  have k : ‖(s:ℝ)‖ ≤ 1 := by rw [Real.norm_eq_abs,abs_of_nonneg s.property.1]; exact s.property.2
  have w : ‖(s:ℝ)^2‖ ≤ 1 := by rw [norm_pow]; nlinarith [norm_nonneg (s:ℝ)]
  unfold scale
  simp only [norm_smul]
  exact max_le_max (mul_le_of_le_one_left (norm_nonneg _) k)
    ((mul_le_of_le_one_left (norm_nonneg _) w).trans (rescale_le _ _))

theorem speed_scale (s t : Clock) (x : Stage) : speed (scale s x) t=(s:ℝ) • speed x (s*t) := by
  rw [speed_eq,speed_eq,smul_add,← J_scale]
  simp [scale,sq,smul_smul]

theorem position_scale (s t : Clock) (x : Stage) : position (scale s x) t=position x (s*t) := by
  have h : speed (scale s x) = (s:ℝ) • rescale s (speed x) :=
    ContinuousMap.ext (fun u => speed_scale s u x)
  rw [position_eq,position_eq,h,map_smul]
  exact J_scale _ _ _

theorem position_D (x : Stage) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivWithinAt (sample (position x)) (sample (speed x) t) (Icc (0:ℝ) 1) t :=
  J_D _ ht

theorem speed_D (x : Stage) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivWithinAt (sample (speed x)) (sample x.2 t) (Icc (0:ℝ) 1) t :=
  (J_D x.2 ht).const_add x.1

#print axioms straight
#print axioms scale_le
#print axioms speed_scale
#print axioms position_scale
#print axioms position_D
#print axioms speed_D
end PC3461.Geodesic
end
