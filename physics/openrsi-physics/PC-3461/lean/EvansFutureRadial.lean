import EvansFutureSplit

/-! Apply the exact cancellations to the same five columns used at
the certified crossing. No division by the radius at zero is needed. -/
open Set Finset
open scoped ContDiff
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2200000
noncomputable section
namespace PC3461.Evans.Future
open Radial

def quotColumn (s : Rate) (j : Fin 5) (l : Fin 10) (y : ℝ) :=
  if l = 0 then (T s j y).1 0 else if l.val < 4 then (S s j y).1 l else (X s j y).1 l

theorem smooth_quot (s : Rate) (j : Fin 5) (l : Fin 10) :
    ContDiffOn ℝ ∞ (quotColumn s j l) strip := by
  unfold quotColumn
  by_cases h : l = 0
  · simp only [h,ite_true]
    exact contDiffOn_pi.mp (smooth_t s j).fst (0 : Fin 10)
  by_cases h' : l.val < 4
  · simp only [h,ite_false,h',ite_true]
    exact contDiffOn_pi.mp (smooth_s s j).fst l
  simp only [h,ite_false,h']
  exact contDiffOn_pi.mp (smooth_x s j).fst l

theorem factor_column (s : Rate) (j : Fin 5) {y : ℝ} (hy : y ∈ inside) (l : Fin 10) :
    (X s j y).1 l = y ^ order l * quotColumn s j l y := by
  have ht := Horizon.no_time (X s j y)
  have hp := congrArg (fun z : Horizon.Jet => z.1 l) (split_column s j hy)
  simp only [Prod.fst_add,Pi.add_apply,Prod.smul_fst,Pi.smul_apply,smul_eq_mul] at hp
  by_cases hl : l.val < 4
  · rw [hp]
    have hz : (Horizon.P (X s j y)).1 l = 0 := by
      fin_cases l <;> first | exact ht.1 | exact ht.2.1 | simp at hl
    rw [hz,zero_add]
    by_cases h : l = 0
    · subst l
      simp only [order,quotColumn,ite_true,split_time s j hy]
      ring
    · simp [quotColumn,h,hl,order]
  have h : l ≠ 0 := by intro e; subst l; simp at hl
  simp [quotColumn,h,hl,order]

theorem radial_regular (s : Rate) (a : Amplitude) :
    ∃ q : ℝ → (Fin 10 → ℝ), ContDiffOn ℝ ∞ q (Ico 0 (Pack.cut .inner)) ∧
    ∀ y ∈ Ioo 0 (Pack.cut .inner), ∀ l : Fin 10,
      physicalSum .inner s a y (Fin.castAdd 10 l) =
        radialEnvelope .inner s y * y ^ order l * q y l := by
  refine ⟨fun y l => ∑ j, quotColumn s j l y * a j,?_,?_⟩
  · exact contDiffOn_pi.mpr fun l => ContDiffOn.sum fun j _ =>
      (smooth_quot s j l).mul contDiffOn_const
  · intro y hy l
    have hw : (Pack.weights .inner l : ℝ)/4 = Horizon.weights l := by
      fin_cases l <;> norm_num [Pack.weights,Horizon.weights]
    simp only [physicalSum,physicalJet,Symbol.diagonal,Fin.append_left,hw,mul_sum]
    apply sum_congr rfl
    intro j _
    have he := factor_column s j hy l
    change Horizon.weights l * ((Pack.family .inner).col s j).y (Symbol.arg .inner y)
      (Fin.castAdd 10 l) = _ at he
    rw [mul_assoc _ (Horizon.weights l),he]
    ring

#print axioms factor_column
#print axioms radial_regular
end PC3461.Evans.Future
