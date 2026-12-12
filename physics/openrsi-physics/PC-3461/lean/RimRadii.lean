import RimVolume

/- The two complex amplitudes in the sphere lift. The first argument
of arrange is the collapsing coordinate on the chosen side. -/
open Set Filter Topology
open scoped ContDiff ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
namespace PC3461.Bridge.Rim
open LensTorus Polar Global

def side (l : Bool) : ℝ := if l then 1 else -1
def arrange {E : Type*} (l : Bool) (x y : E) := if l then (x,y) else (y,x)

variable {k : Raw} {l : Bool} (b : k.Axis (side l))

def slope (z : ℂ) := weight b ‖z‖/k.b
def shrink (z : ℂ) := Real.sqrt (slope b z)
def remain (z : ℂ) := Real.sqrt (1 - ‖z‖^2*slope b z)

theorem smooth_shrink (g : k.Geometry) : ContDiffAt ℝ ∞ (shrink b) 0 :=
  ((even_disk b.pos (weight_even b)).div_const k.b).sqrt (by
    simpa using (div_pos (weight_zero b) g.ordered).ne')

theorem smooth_remain : ContDiffAt ℝ ∞ (remain b) 0 := by
  have m : ContDiffAt ℝ ∞ (fun z : ℂ => ‖z‖^2) 0 := by
    simp only [Complex.sq_norm,Complex.normSq_apply]
    exact ((Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)).contDiffAt
  exact ((contDiffAt_const (c := (1 : ℝ))).sub (m.mul ((even_disk b.pos (weight_even b)).div_const k.b))).sqrt (by simp)

theorem shape (g : k.Geometry) (z : ℂ) (hz : ‖z‖ < b.R) :
    radii (Norm.Frame.ψ 0 k.b (k.volume (k.ray (side l) ‖z‖))) =
      arrange l (↑(‖z‖*shrink b z) : ℂ) (remain b z : ℂ) := by
  have f := volume g b (x:=‖z‖) ⟨norm_nonneg _,hz⟩
  have ne := g.ordered.ne'
  have e : k.volume 0=0 := by simp [Raw.volume]
  have w : Real.sqrt (‖z‖^2*(weight b ‖z‖/k.b)) = ‖z‖*shrink b z := by
    rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (norm_nonneg _)]
    rfl
  cases l
  · simp only [side,Bool.false_eq_true,ite_false,Raw.ray_right,sub_zero] at f
    have d : k.volume k.L=k.b := rfl
    have h : Norm.Frame.ψ 0 k.b (k.volume (k.ray (side false) ‖z‖)) =
        1-2*‖z‖^2*(weight b ‖z‖/k.b) := by
      simp only [side,Bool.false_eq_true,ite_false,Raw.ray_right,Norm.Frame.ψ,Norm.Frame.α,sub_zero]
      field_simp
      rw [d] at f
      linarith
    rw [h]
    let p := weight b ‖z‖/k.b
    change radii (1-2*‖z‖^2*p)=_
    rw [radii,show (1+(1-2*‖z‖^2*p))/2=1-‖z‖^2*p by ring,
      show (1-(1-2*‖z‖^2*p))/2=‖z‖^2*p by ring]
    exact Prod.ext rfl (congrArg Complex.ofReal w)
  simp only [side,ite_true,Raw.ray_left,e,sub_zero] at f
  have h : Norm.Frame.ψ 0 k.b (k.volume (k.ray (side true) ‖z‖)) =
      2*‖z‖^2*(weight b ‖z‖/k.b)-1 := by
    simp only [side,ite_true,Raw.ray_left,Norm.Frame.ψ,Norm.Frame.α,sub_zero]
    rw [f]
    ring
  rw [h]
  let p := weight b ‖z‖/k.b
  change radii (2*‖z‖^2*p-1)=_
  rw [radii,show (1+(2*‖z‖^2*p-1))/2=‖z‖^2*p by ring,
    show (1-(2*‖z‖^2*p-1))/2=1-‖z‖^2*p by ring]
  exact Prod.ext (congrArg Complex.ofReal w) rfl

#print axioms smooth_shrink
#print axioms smooth_remain
#print axioms shape
end PC3461.Bridge.Rim
end
