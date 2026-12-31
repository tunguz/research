import Turns.ReversalMixedQuadraticFactorBase

/-! # A fixed linear denominator along the two active axes -/
noncomputable section
namespace Turns.Reversal.ProjectionMoments.Pole.Explicit.Quadratic

open PowerSeries RepeatDegree
variable {R : Type*} [CommRing R]

private theorem scalarC (a : R⟦X⟧) :
    Input.Formula.scalar (φ (A R)) (C (C a)) = liftC a := by
  change C (lift (A R) (const (C (C a)))) = C (C (const (C a)))
  congr 1
  ext1 n
  ext1
  ext1 e
  rw [coeff_lift,coeff_C]
  simp only [const, AddMonoidAlgebra.coeff_single,Finsupp.single_apply]
  split <;> split <;> simp_all [coeff_C]

private theorem scalarX :
    Input.Formula.scalar (φ (A R)) X = C X := by
  change C (lift (A R) (const X)) = C X
  congr 1
  ext1 n
  ext1
  ext1 e
  rw [coeff_lift,coeff_X]
  simp only [const, AddMonoidAlgebra.coeff_single,Finsupp.single_apply]
  split <;> split <;> simp_all [coeff_X, show (1 : Phases (A R)) = AddMonoidAlgebra.single 0 1 by rfl,AddMonoidAlgebra.coeff_single]

private theorem phase (j : Fin 3) :
    φ (A R) (V j) = VV j := by
  change C (lift (A R) (V j)) = C (C (V j))
  congr 1
  ext1 n
  ext1
  ext1 e
  rw [coeff_lift,coeff_C]
  simp only [V, AddMonoidAlgebra.coeff_single,Finsupp.single_apply]
  split <;> split <;> simp_all [coeff_one]

variable (M B ρ ℓ : R)
open Input.Formula

private theorem active_H (j : Fin 3) :
    H (family M B ρ ℓ 0 0 0) (φ (A R)) X (C X) j =
      line M (ρ*M^2) + VV j * slope M := by
  simp only [H, L, Input.w, family, val, map_sub, map_pow, map_mul, scalar_const,
    map_add, map_zero, map_one, mul_zero, add_zero, zero_mul, sub_zero,
    scalarC, scalarX, phase,line,slope]
  ring

private theorem active_F (j : Fin 3) :
    F (family M B ρ ℓ 0 0 0) (φ (A R)) X (C X) j =
      line (M-B) (ρ*M^2+ℓ) + VV j * slope (M-B) := by
  simp only [F, L, Input.w, family, val, map_sub, map_pow, map_mul, scalar_const,
    map_add, map_zero, map_one, mul_zero, add_zero, zero_mul, sub_zero,
    scalarC, scalarX, phase,line,slope]
  ring

private theorem active_pair (j k : Fin 3) :
    pairTerm (family M B ρ ℓ 0 0 0) (φ (A R)) X (C X) j k = 0 := by
  simp only [pairTerm, family,val,map_mul,scalar_const,map_zero,zero_mul,mul_zero]

private theorem algebra (h f s r x y h₂ f₂ : R) :
    let h₀ := h+x*s
    let h₁ := h+y*s
    let f₀ := f+x*r
    let f₁ := f+y*r
    let d := h₂-f₂-f₂
    f₀*f₁*f₂+(h₀-f₀)*f₁*f₂+(h₁-f₁)*f₂*f₀+(h₂-f₂)*f₀*f₁ =
      f*(h*f₂+h*f₂+d*f)+x*(s*f₁*f₂+h₁*r*f₂+d*r*f₁)+y*(h*r*f₂+s*f*f₂+d*f*r) := by
  dsimp only
  ring

private theorem near_slope (a : R) :
    Near 2 (PowerSeries.map constantCoeff (slope a)) (C (C a) * X) := by
  have hy : Near 2 (X : PS R⟦X⟧) X := by
    simpa only [map_X] using Near.lift (R := R⟦X⟧) (m := 2) X
  have hc : Near 2 (C (scalar R⟦X⟧ (C a))) (C (C a)) := by
    simpa only [map_C] using Near.lift (R := R⟦X⟧) (m := 2) (C (C a))
  simpa only [slope, liftC, RingHom.comp_apply, map_mul, map_C, map_X, constantCoeff_C] using hc.mul hy

private theorem near_line (a r : R) :
    Near 2 (PowerSeries.map constantCoeff (line a r)) (1-C (C a) * X) := by
  have ho : Near 2 (1 : PS R⟦X⟧) 1 := by
    simpa only [map_one] using Near.lift (R := R⟦X⟧) (m := 2) 1
  simpa only [line, slope, liftC, RingHom.comp_apply, map_mul, map_C, map_X, constantCoeff_C,
    map_add, map_sub, map_one,constantCoeff_X,map_zero,mul_zero,add_zero,zero_mul,mul_one]
    using ho.sub (near_slope a)

private theorem near_axis (a r : R) :
    Near 2 (PowerSeries.map constantCoeff (line a r + VV 2 * slope a)) 1 := by
  have hv : Near 2 (PowerSeries.map constantCoeff (VV 2 : Double (A R))) 1 := by
    rw [VV,map_C,constantCoeff_C]
    exact Near.phase 2
  rw [map_add,map_mul]
  simpa only [one_mul,sub_add_cancel] using (near_line a r).add (hv.mul (near_slope a))

/-- The exact active-coordinate split and the inactive factor at grading zero. -/
theorem factor :
    ∃ G U W : Double (A R),
      graded (family M B ρ ℓ 0 0 0) = embed (front M B ρ ℓ)*G + VV 0*U + VV 1*W ∧
      admissible G ∧ admissible U ∧ admissible W ∧
      Near 2 (PowerSeries.map constantCoeff G) ↑(Decay.PoleGroup.factor (C (M+B))) := by
  let h := line M (ρ*M^2)
  let f := line (M-B) (ρ*M^2+ℓ)
  let s := slope M
  let r := slope (M-B)
  let h₁ := h+VV 1*s
  let f₁ := f+VV 1*r
  let h₂ := h+VV 2*s
  let f₂ := f+VV 2*r
  let d := h₂-f₂-f₂
  have hh : admissible h := line_adm _ _
  have hf : admissible f := line_adm _ _
  have hs : admissible s := slope_adm _
  have hr : admissible r := slope_adm _
  have hh₁ : admissible h₁ := hh.add ((admissible.phase _).mul hs)
  have hf₁ : admissible f₁ := hf.add ((admissible.phase _).mul hr)
  have hh₂ : admissible h₂ := hh.add ((admissible.phase _).mul hs)
  have hf₂ : admissible f₂ := hf.add ((admissible.phase _).mul hr)
  have hd : admissible d := (hh₂.sub hf₂).sub hf₂
  refine ⟨h*f₂+h*f₂+d*f, s*f₁*f₂+h₁*r*f₂+d*r*f₁, h*r*f₂+s*f*f₂+d*f*r, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [graded, value, delta, active_H, active_F, active_pair, zero_mul, sub_zero, embed_front]
    exact algebra h f s r (VV 0) (VV 1) h₂ f₂
  · exact ((hh.mul hf₂).add (hh.mul hf₂)).add (hd.mul hf)
  · exact (((hs.mul hf₁).mul hf₂).add ((hh₁.mul hr).mul hf₂)).add ((hd.mul hr).mul hf₁)
  · exact (((hh.mul hr).mul hf₂).add ((hs.mul hf).mul hf₂)).add ((hd.mul hf).mul hr)
  · have nh₂ : Near 2 (PowerSeries.map constantCoeff h₂) 1 := near_axis _ _
    have nf₂ : Near 2 (PowerSeries.map constantCoeff f₂) 1 := near_axis _ _
    have nd : Near 2 (PowerSeries.map constantCoeff d) (1-1-1) := by
      rw [show d = h₂-f₂-f₂ by rfl,map_sub,map_sub]
      exact (nh₂.sub nf₂).sub nf₂
    have k := (near_line M (ρ*M^2)).mul nf₂
    rw [map_add,map_add,map_mul,map_mul]
    have eq : (↑(Decay.PoleGroup.factor (C (M+B))) : R⟦X⟧⟦X⟧) =
        (1-C (C M)*X)*1+(1-C (C M)*X)*1+(1-1-1)*(1-C (C (M-B))*X) := by
      simp only [Decay.PoleGroup.factor, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_one,
        Polynomial.coe_C,Polynomial.coe_X,Polynomial.coe_add,map_add,map_sub]
      ring
    rw [eq]
    exact (k.add k).add (nd.mul (near_line (M-B) (ρ*M^2+ℓ)))

end Turns.Reversal.ProjectionMoments.Pole.Explicit.Quadratic
