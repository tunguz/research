import EvansUnscale

/-! The rational system has no interior poles. Its component equations
give smoothness of all the physical jet entries, up to y=1 from either
side. No estimate on derivatives of witness polynomials is used. -/
open Set Finset Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace PC3461.Evans

theorem radial_uniqueDiff (b : Side) : UniqueDiffOn ℝ (radialInterval b) := by
  cases b
  · exact uniqueDiffOn_Ioc _ _
  · exact uniqueDiffOn_Ici _

theorem radial_number_smooth (u : ℝ) (z : List Symbol.Piece) :
    ContDiff ℝ ∞ (fun y => Symbol.Fraction.param y u z) := by
  induction z with
  | nil => simp only [Symbol.Fraction.param]; exact contDiff_const
  | cons a z ih =>
    simp only [Symbol.Fraction.param]
    exact ((contDiff_const.mul (contDiff_id.pow a.r)).mul contDiff_const).add ih

theorem radial_fraction_smooth (u : ℝ) (z : Symbol.Fraction) :
    ContDiffOn ℝ ∞ (fun y => z.val y u) (Ioi 0) := by
  let d := z.den
  let D := fun y : ℝ => (d.c:ℝ) * y^d.r * (5*y+7)^d.x * (5*y+26)^d.a *
    (125*y^2 + 350*y + 1176)^d.z
  have hp (y : ℝ) (hy : y ∈ Ioi (0:ℝ)) : D y ≠ 0 := by
    have hy' : 0 < y := hy
    have hc := d.hc
    dsimp only [D]
    positivity
  have hd : ContDiff ℝ ∞ D := by unfold D; fun_prop
  exact (radial_number_smooth u z.num).contDiffOn.mul (hd.contDiffOn.inv hp)

theorem radial_coeff_smooth (u : ℝ) (i j : Fin 20) :
    ContDiffOn ℝ ∞ (fun y => Symbol.coeff y u i j) (Ioi 0) :=
  radial_fraction_smooth _ _

theorem radial_solution_smooth {b : Side} {u : ℝ} {J : ℝ → Jet}
    (h : ∀ y ∈ radialInterval b, ∀ i, HasDerivWithinAt (fun t => J t i)
      ((∑ j, Symbol.coeff y u i j * J y j) / y) (radialInterval b) y) :
    ContDiffOn ℝ ∞ J (radialInterval b) := by
  have he := radial_uniqueDiff b
  have hm : radialInterval b ⊆ Ioi 0 := fun _ hy => radial_positive hy
  apply contDiffOn_infty.mpr
  intro n
  induction n with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun y hy => (hasDerivWithinAt_pi.mpr (h y hy)).continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_pi]
    intro i
    rw [contDiffOn_succ_iff_derivWithin he]
    refine ⟨fun y hy => (h y hy i).differentiableWithinAt,by simp,?_⟩
    have ha (j : Fin 20) (_ : j ∈ Finset.univ) :
        ContDiffOn ℝ n (fun y => Symbol.coeff y u i j * J y j) (radialInterval b) :=
      ((contDiffOn_infty.mp (radial_coeff_smooth u i j) n).mono hm).mul
        (contDiffOn_pi.mp ih j)
    apply ((ContDiffOn.sum ha).div contDiffOn_id (fun _ hy => (radial_positive hy).ne')).congr
    exact fun y hy => (h y hy i).derivWithin (he _ hy)

theorem physicalJet_smooth (b : Side) (s : Rate) (j : Fin 5) :
    ContDiffOn ℝ ∞ (physicalJet b s j) (radialInterval b) :=
  radial_solution_smooth (u := w s) (fun _ hy => physicalJet_within b s j hy)

theorem physicalSum_smooth (b : Side) (s : Rate) (a : Amplitude) :
    ContDiffOn ℝ ∞ (physicalSum b s a) (radialInterval b) :=
  radial_solution_smooth (u := w s) (fun _ hy => physicalSum_within b s a hy)

theorem radial_upper_row (l : Fin 10) (j : Fin 20) :
    Symbol.evolution (Fin.castAdd 10 l) j =
      if Fin.natAdd 10 l = j then Symbol.Fraction.one else Symbol.Fraction.zero := by
  fin_cases l <;> fin_cases j <;> rfl

theorem radial_upper_action (y u : ℝ) (l : Fin 10) (v : Jet) :
    (∑ j, Symbol.coeff y u (Fin.castAdd 10 l) j * v j) = v (Fin.natAdd 10 l) := by
  have hm (j : Fin 20) : Symbol.coeff y u (Fin.castAdd 10 l) j * v j =
      if Fin.natAdd 10 l = j then v j else 0 := by
    rw [Symbol.coeff,radial_upper_row]
    split <;> simp [Symbol.Fraction.one,Symbol.Fraction.zero,Symbol.Fraction.val,
      Symbol.Fraction.param]
  simp only [hm,sum_ite_eq,Finset.mem_univ,ite_true]

theorem physicalSum_first (b : Side) (s : Rate) (a : Amplitude) {y : ℝ}
    (hy : y ∈ radialInterior b) (l : Fin 10) :
    HasDerivAt (fun t => physicalSum b s a t (Fin.castAdd 10 l))
      (physicalSum b s a y (Fin.natAdd 10 l) / y) y := by
  have h := physicalSum_deriv b s a hy (Fin.castAdd 10 l)
  rwa [radial_upper_action] at h

theorem physicalSum_second (b : Side) (s : Rate) (a : Amplitude) {y : ℝ}
    (hy : y ∈ radialInterior b) (l : Fin 10) :
    HasDerivAt (fun t => physicalSum b s a t (Fin.natAdd 10 l) / t)
      (((∑ j, Symbol.coeff y (w s) (Fin.natAdd 10 l) j * physicalSum b s a y j) -
        physicalSum b s a y (Fin.natAdd 10 l)) / y^2) y := by
  have hp := (radial_positive (radial_mem hy).1).ne'
  refine ((physicalSum_deriv b s a hy (Fin.natAdd 10 l)).div (hasDerivAt_id' y) hp).congr_deriv ?_
  rw [div_mul_cancel₀ _ hp,mul_one]

#print axioms physicalSum_first
#print axioms physicalSum_second
#print axioms radial_coeff_smooth
#print axioms physicalJet_smooth
#print axioms physicalSum_smooth
end PC3461.Evans
