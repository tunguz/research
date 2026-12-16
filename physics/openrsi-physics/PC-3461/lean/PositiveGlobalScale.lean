import PositiveGlobalScaleVacuum

/-! The positive classification for the actual, unnormalized orbit
interval. The two original warp values and the central determinant
determine every parameter entering the Kerr comparison. -/
open Set BiaxialHorizon
set_option autoImplicit false
noncomputable section
namespace PC3461.PositiveGlobal

variable {Λ b : ℝ} {d : OrbitData}

theorem classified (hl : 0 < Λ) (h : RegularSphericalData 0 b d) (v : VacuumEquations Λ 0 b d) :
    RegularSphericalData (-1) 1 (resize b d) ∧ VacuumEquations Λ (-1) 1 (resize b d) ∧
      ∃ m a c : ℝ, Positive.Profile Λ m a c (resize b d) ∧
        Positive.Domain Λ (|a|/m) (c/m) ∧
        ∃ R M A B : ℝ, PositiveKerr.Match Λ (|a|/m) (c/m) R M A B := by
  have hv := vacuum h.interval_nonempty v
  exact ⟨regular h,hv,Positive.necessary hl (regular h) hv⟩

def meanWarp (b : ℝ) (d : OrbitData) := (d.gamma b + d.gamma 0)/2
def slopeWarp (b : ℝ) (d : OrbitData) := (d.gamma b - d.gamma 0)/2
def centre (Λ b : ℝ) (d : OrbitData) :=
  d.gamma (half b) * ((half b)⁻¹ ^ 2 * d.determinant (half b)) - 3*Λ*meanWarp b d

theorem recover {m a c : ℝ} (p : Positive.Profile Λ m a c (resize b d)) :
    meanWarp b d = m ∧ slopeWarp b d = a ∧ centre Λ b d = c := by
  have hl := p.warp (show (-1:ℝ) ∈ Icc (-1:ℝ) 1 by norm_num)
  have hr := p.warp (show (1:ℝ) ∈ Icc (-1:ℝ) 1 by norm_num)
  simp only [resize,Function.comp_apply,back_left,back_right] at hl hr
  have hm : meanWarp b d = m := by unfold meanWarp; linarith
  refine ⟨hm,by unfold slopeWarp; linarith,?_⟩
  have hc := p.radial 0 (by norm_num)
  rw [det_change] at hc
  simp only [resize,Function.comp_apply,back,zero_add,mul_one] at hc
  unfold centre
  rw [hm]
  linarith

theorem parameters (hl : 0 < Λ) (h : RegularSphericalData 0 b d) (v : VacuumEquations Λ 0 b d) :
    let s := |slopeWarp b d| / meanWarp b d
    let t := centre Λ b d / meanWarp b d
    Positive.Profile Λ (meanWarp b d) (slopeWarp b d) (centre Λ b d) (resize b d) ∧
      Positive.Domain Λ s t ∧ ∃ R M A B : ℝ, PositiveKerr.Match Λ s t R M A B := by
  obtain ⟨_,_,m,a,c,hp,hk⟩ := classified hl h v
  obtain ⟨hm,ha,hc⟩ := recover hp
  dsimp only
  rw [hm,ha,hc]
  exact ⟨hp,hk⟩

#print axioms classified
#print axioms recover
#print axioms parameters
end PC3461.PositiveGlobal
end
