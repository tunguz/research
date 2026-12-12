import KerrLimit

/- The corotating dilation is an actual smooth affine coordinate
change for every nonzero parameter. The physical mass and angular
velocities in the pullback use the unscaled Kerr--Schild variables. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace PC3461.Kerr
open Global AdSGeometry

variable (p : Horizon) {ε : ℝ}
def angles : E →L[ℝ] Plane :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => ![θ x,η x]
      map_add' := by intro x y; ext i; fin_cases i <;> simp
      map_smul' := by intro c x; ext i; fin_cases i <;> simp }

def rate (ε : ℝ) : E →L[ℝ] Plane :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => p.basis (angles x)+(v x/ε) • p.Ω p.R
      map_add' := by intro x y; simp [add_div,add_smul]; abel
      map_smul' := by intro c x; simp [mul_div_assoc,smul_smul] }

def velocity (ε : ℝ) : E →L[ℝ] E :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => (v x/ε,ε*r x,ξ x,rate p ε x 0,rate p ε x 1)
      map_add' := by intro x y; simp [add_div,mul_add]
      map_smul' := by intro c x; simp [mul_div_assoc]; ring }

def scale (ε : ℝ) (x : E) : E :=
  (v x/ε,p.r+ε*r x,ξ x,rate p ε x 0,rate p ε x 1)
def unscale (ε : ℝ) (x : E) : E :=
  let u := p.basis.symm (angles x-v x • p.Ω p.R)
  (ε*v x,(r x-p.r)/ε,ξ x,u 0,u 1)

theorem rate_eq (ε : ℝ) (x : E) :
    rate p ε x = p.basis (angles x)+(v x/ε) • p.Ω p.R := rfl

theorem coordinates (ε : ℝ) (x : E) :
    v (scale p ε x)=v x/ε ∧ r (scale p ε x)=p.r+ε*r x ∧
    ξ (scale p ε x) = ξ x ∧ angles (scale p ε x)=rate p ε x := by
  refine ⟨rfl,rfl,rfl,?_⟩
  ext i
  fin_cases i <;> rfl

theorem invertible (h : ε ≠ 0) :
    Function.LeftInverse (unscale p ε) (scale p ε) ∧
    Function.RightInverse (unscale p ε) (scale p ε) := by
  constructor
  · intro x
    obtain ⟨a,b,c,d⟩ := coordinates p ε x
    unfold unscale
    rw [a,b,c,d,rate_eq,add_sub_cancel_right,LinearEquiv.symm_apply_apply,
      add_sub_cancel_left,mul_div_cancel₀ _ h,mul_div_cancel_left₀ _ h]
    rfl
  intro x
  have ea : angles (unscale p ε x) = p.basis.symm (angles x-v x • p.Ω p.R) := by
    ext i
    fin_cases i <;> rfl
  have ev : v (unscale p ε x)/ε = v x := mul_div_cancel_left₀ _ h
  unfold scale
  rw [ev,rate_eq,ea,ev,LinearEquiv.apply_symm_apply,sub_add_cancel]
  change (v x,p.r+ε*((r x-p.r)/ε),ξ x,θ x,η x) = _
  rw [mul_div_cancel₀ _ h,add_sub_cancel]
  rfl

theorem smooth (ε : ℝ) : ContDiff ℝ ∞ (scale p ε) ∧ ContDiff ℝ ∞ (unscale p ε) := by
  constructor
  · unfold scale
    fun_prop
  unfold unscale
  dsimp only
  let A := p.basis.symm.toLinearMap.toContinuousLinearMap
  change ContDiff ℝ ∞ (fun x => (ε*v x,(r x-p.r)/ε,ξ x,
    A (angles x-v x • p.Ω p.R) 0,A (angles x-v x • p.Ω p.R) 1))
  fun_prop

theorem differential (ε : ℝ) (x : E) : D (scale p ε) x = velocity p ε := by
  have e : scale p ε = fun y => (0,p.r,0,0,0)+velocity p ε y := by
    funext y
    change _ = (0,p.r,0,0,0)+(v y/ε,ε*r y,ξ y,rate p ε y 0,rate p ε y 1)
    simp [scale]
  rw [e]
  exact ((velocity p ε).hasFDerivAt.const_add _).fderiv

theorem turns (ε : ℝ) (x : E) (w : Plane) :
    scale p ε (shift x w) = shift (scale p ε x) (p.basis w) := by
  have e : angles (shift x w) = angles x + (2*Real.pi) • w := by
    ext i
    fin_cases i
    · exact shift_theta x w
    exact shift_eta x w
  have a : rate p ε (shift x w) = rate p ε x + (2*Real.pi) • p.basis w := by
    rw [rate_eq,e,map_add,map_smul,shift_v,rate_eq]
    abel
  apply coords
  · rw [shift_v]; exact congrArg (fun t => t/ε) (shift_v x w)
  · rw [shift_r]; exact congrArg (fun t => p.r+ε*t) (shift_r x w)
  · rw [shift_x]; exact shift_x x w
  · rw [shift_theta]; exact congrFun a 0
  rw [shift_eta]; exact congrFun a 1

def ambient (x t : E) := p.KS (ξ x) ((r x)^2) (v t) (r t) (ξ t) (angles t)

theorem pullback_eq (ε : ℝ) (x t : E) :
    ambient p (scale p ε x) (D (scale p ε) x t) =
      p.scaled (ξ x) (r x) (v t) (r t) (ξ t) (p.basis (angles t)) ε := by
  have a : angles (velocity p ε t) = rate p ε t := by
    ext i
    fin_cases i <;> rfl
  rw [differential,ambient,a,rate_eq]
  rfl

theorem pullback {x : E} (hx : ξ x ∈ J) (t : E) :
    Tendsto (fun ε => ambient p (scale p ε x) (D (scale p ε) x t)) (𝓝[≠] (0:ℝ))
      (𝓝 (Norm.metric p.data p.c x t t)) := by
  simp only [pullback_eq]
  rw [← p.metric hx]
  exact p.limit hx _ _ _ _ _

#print axioms invertible
#print axioms smooth
#print axioms differential
#print axioms turns
#print axioms pullback_eq
#print axioms pullback
end PC3461.Kerr
end
