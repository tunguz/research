import KerrSchild

/- Corotating scaling at the multiple root. The expression in
regular form contains no division by the scaling parameter. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1450000
noncomputable section
namespace PC3461.Kerr.Horizon
open Global
variable (p : Horizon) {x t ε : ℝ}

def gradient (t : ℝ) : Plane :=
  ![p.a*p.C/(p.A*p.A₀ t),p.b*p.D/(p.B*p.B₀ t)]
def square (ρ ε : ℝ) := (p.r+ε*ρ)^2
def linTerm (ρ ε : ℝ) := ρ*(2*p.r+ε*ρ)
def corrected (ρ V : ℝ) (u : Plane) (ε : ℝ) :=
  u + (p.linTerm ρ ε*V) • p.gradient (p.square ρ ε)
def scaled (x ρ V dr dx : ℝ) (u : Plane) (ε : ℝ) :=
  p.KS x (p.square ρ ε) (V/ε) (ε*dr) dx (u+(V/ε) • p.Ω p.R)

def regularized (x ρ V dr dx : ℝ) (u : Plane) (ε : ℝ) :=
  let t := p.square ρ ε
  let a := p.corrected ρ V u ε
  p.F x t*(ε*dr)^2+p.U₀ x t/p.Δ x/(4*(1-x^2))*dx^2+p.diag x t a a+
    p.mass/p.U₀ x t*(p.F x t*(ε*dr)-p.one x a)^2+
    2*(p.mass/p.U₀ x t)*p.χ x t*p.F x t*V*dr-
    (p.linTerm ρ ε)^2*(p.E₀ t/(p.A₀ t*p.B₀ t))*(p.χ x t*V^2-2*V*ε*p.one x a)

theorem square_sub (ρ ε : ℝ) : p.square ρ ε-p.R = ε*p.linTerm ρ ε := by
  unfold square R linTerm
  ring

theorem angular_change (ht : 0<t) : p.Ω p.R = p.Ω t + (t-p.R) • p.gradient t := by
  ext i
  have e : p.A₀ p.R = p.A := rfl
  have f : p.B₀ p.R = p.B := rfl
  fin_cases i <;> simp [Ω,gradient,e,f]
  · field_simp [(p.pA₀ ht).ne',p.pA.ne']
    unfold A A₀ f₀ C
    ring
  field_simp [(p.pB₀ ht).ne',p.pB.ne']
  unfold B B₀ f₀ D
  ring

theorem gradient_at : (2*p.r) • p.gradient p.R = p.e := by
  ext i
  fin_cases i <;> simp [gradient,e,A₀,B₀,A,B] <;> ring

theorem correct (ρ V : ℝ) (u : Plane) (hε : ε ≠ 0) (ht : 0 < p.square ρ ε) :
    u+(V/ε) • p.Ω p.R = p.corrected ρ V u ε+(V/ε) • p.Ω (p.square ρ ε) := by
  rw [p.angular_change ht,p.square_sub,corrected,smul_add,smul_smul,
    show V/ε*(ε*p.linTerm ρ ε) = p.linTerm ρ ε*V by field_simp]
  abel

theorem cancel (hx : x ∈ I) (ρ V dr dx : ℝ) (u : Plane) (hε : ε ≠ 0)
    (ht : 0 < p.square ρ ε) :
    p.scaled x ρ V dr dx u ε = p.regularized x ρ V dr dx u ε := by
  rw [scaled,p.correct ρ V u hε ht,p.generator hx ht,p.square_sub]
  unfold regularized
  dsimp only
  congr 1
  · congr 1
    field_simp
  rw [mul_pow]
  field_simp

theorem positive (ρ : ℝ) : ∀ᶠ ε in 𝓝 (0:ℝ), 0 < p.square ρ ε := by
  have h : Continuous (p.square ρ) := by unfold square; fun_prop
  exact h.continuousAt.eventually (lt_mem_nhds (by simpa [square,R] using p.pR))

theorem gradient_cont : ContinuousAt p.gradient p.R := by
  rw [continuousAt_pi]
  intro i
  have h : 0 < p.A₀ p.R := p.pA
  have k : 0 < p.B₀ p.R := p.pB
  fin_cases i <;> simp only [gradient]
  · exact continuousAt_const.div (continuousAt_const.mul (by unfold A₀; fun_prop))
      (mul_pos p.pA h).ne'
  exact continuousAt_const.div (continuousAt_const.mul (by unfold B₀; fun_prop))
    (mul_pos p.pB k).ne'

theorem square_zero (ρ : ℝ) : p.square ρ 0 = p.R := by simp [square,R]
theorem corrected_zero (ρ V : ℝ) (u : Plane) : p.corrected ρ V u 0 = u + (ρ*V) • p.e := by
  rw [corrected,p.square_zero,← p.gradient_at,smul_smul]
  simp [linTerm]
  congr 1
  ring

theorem corrected_cont (ρ V : ℝ) (u : Plane) : ContinuousAt (p.corrected ρ V u) 0 := by
  have h : ContinuousAt p.gradient (p.square ρ 0) := by rw [p.square_zero]; exact p.gradient_cont
  have hs : ContinuousAt (p.square ρ) 0 := by unfold square; fun_prop
  exact continuousAt_const.add ((show ContinuousAt (fun ε => p.linTerm ρ ε*V) 0 by
    unfold linTerm; fun_prop).smul (h.comp hs))

#print axioms angular_change
#print axioms cancel
#print axioms corrected_cont
end PC3461.Kerr.Horizon
end
