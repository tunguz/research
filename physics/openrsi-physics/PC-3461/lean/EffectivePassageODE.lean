import EffectivePassage
import Mathlib.Analysis.Calculus.MeanValue

/- EFFECTIVE_BAND.md §1. The comparison yielding |r| ≤ 3, the energy
integral, and the oscillation estimates remain external. -/
open Set MeasureTheory
set_option autoImplicit false
noncomputable section
namespace PC3461.Projection.Passage

def Z (p v : ℝ) : ℝ := (p-3*v/2)^2 + 3*v^2/4

structure Equations (D : Data) (G L J : ℝ → ℝ) (a b : ℝ) : Prop where
  pos : ∀ s ∈ Icc a b, 0 ≤ G s ∧ 0 ≤ L s ∧ 0 ≤ J s
  radial : ∀ s ∈ Icc a b, |D.r s| ≤ 3
  constraint : ∀ s ∈ Icc a b,
    D.r s * D.p s = Z (D.p s) (D.v s) + (6*G s + L s + J s - 4)
  X : ∀ s ∈ Icc a b, HasDerivAt D.X (D.v s) s
  h : ∀ s ∈ Icc a b, HasDerivAt D.h (-D.p s) s
  p : ∀ s ∈ Icc a b, HasDerivAt D.p (D.r s * D.p s / 2 - Z (D.p s) (D.v s)) s
  v : ∀ s ∈ Icc a b, HasDerivAt D.v (2*G s + L s - 2 - D.r s * D.v s / 2) s
  r : ∀ s ∈ Icc a b, HasDerivAt D.r (6*G s - 2 - (D.r s)^2/2) s

/-- The two square completions avoid separate velocity assumptions. -/
theorem speeds {g l j p v r : ℝ} (pos : 0 ≤ g ∧ 0 ≤ l ∧ 0 ≤ j)
    (hr : |r| ≤ 3) (eq : r*p = Z p v + (6*g+l+j-4)) :
    6*g+l+j ≤ 13 ∧ |p| ≤ 14 ∧ |v| ≤ 8 := by
  have hr' : r^2 ≤ 3^2 := sq_le_sq.mpr (hr.trans (le_abs_self _))
  unfold Z at eq
  have e : (p-2*r)^2/4 + 3*(v-p/2)^2 + 6*g+l+j = r^2 + 4 := by linarith
  have e' : (p-(r+3*v)/2)^2 + 3*(v-r)^2/4 + 6*g+l+j = r^2 + 4 := by linarith
  obtain ⟨hg,hl,hj⟩ := pos
  have hp : |p-2*r| ≤ 8 := abs_le_of_sq_le_sq
    (by linarith [sq_nonneg (v-p/2)]) (by norm_num)
  have hv : |v-r| ≤ 5 := abs_le_of_sq_le_sq
    (by linarith [sq_nonneg (p-(r+3*v)/2)]) (by norm_num)
  obtain ⟨hr₁,hr₂⟩ := abs_le.mp hr
  obtain ⟨hp₁,hp₂⟩ := abs_le.mp hp
  obtain ⟨hv₁,hv₂⟩ := abs_le.mp hv
  refine ⟨?_,abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩⟩ <;>
    linarith [sq_nonneg (p-2*r),sq_nonneg (v-p/2)]

theorem rates {g l j p v r : ℝ} (pos : 0 ≤ g ∧ 0 ≤ l ∧ 0 ≤ j)
    (hr : |r| ≤ 3) (eq : r*p = Z p v + (6*g+l+j-4)) :
    |v| ≤ 40 ∧ |-p| ≤ 40 ∧ |r*p/2 - Z p v| ≤ 40 ∧
    |2*g+l-2-r*v/2| ≤ 40 ∧ |6*g-2-r^2/2| ≤ 40 := by
  obtain ⟨h,hp,hv⟩ := speeds pos hr eq
  obtain ⟨hg,hl,hj⟩ := pos
  have hr' : r^2 ≤ 3^2 := sq_le_sq.mpr (hr.trans (le_abs_self _))
  have rp : |r*p| ≤ 3*14 := by
    rw [abs_mul]
    exact mul_le_mul hr hp (abs_nonneg _) (by norm_num)
  have rv : |r*v| ≤ 3*8 := by
    rw [abs_mul]
    exact mul_le_mul hr hv (abs_nonneg _) (by norm_num)
  obtain ⟨hp₁,hp₂⟩ := abs_le.mp rp
  obtain ⟨hv₁,hv₂⟩ := abs_le.mp rv
  rw [abs_neg]
  refine ⟨by linarith,by linarith,abs_le.mpr ⟨?_,?_⟩,
    abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩⟩ <;> linarith [sq_nonneg r]

variable {D : Data} {G L J : ℝ → ℝ} {a b : ℝ}

private theorem lip {f w : ℝ → ℝ} (hf : ∀ s ∈ Icc a b, HasDerivAt f (w s) s)
    (hw : ∀ s ∈ Icc a b, |w s| ≤ 40) : LipschitzOnWith 40 f (Icc a b) := by
  refine (convex_Icc a b).lipschitzOnWith_of_nnnorm_deriv_le
    (fun s hs => (hf s hs).differentiableAt) ?_
  intro s hs
  apply NNReal.coe_le_coe.mp
  rw [(hf s hs).deriv]
  simpa [Real.norm_eq_abs] using hw s hs

theorem controlledOfEquations (H : Equations D G L J a b) : Controlled D a b := by
  have h := fun s hs => rates (H.pos s hs) (H.radial s hs) (H.constraint s hs)
  exact ⟨lip H.X (fun s hs => (h s hs).1),
    lip H.h (fun s hs => (h s hs).2.1),lip H.p (fun s hs => (h s hs).2.2.1),
    lip H.v (fun s hs => (h s hs).2.2.2.1),lip H.r (fun s hs => (h s hs).2.2.2.2)⟩

theorem passageOfEquations {n : ℕ} {T ε : ℝ} (hab : a ≤ b) (hz : Spacing n a b)
    (H : Equations D G L J a b) (bound : (∫ z in a..b, energy D z) ≤ 2100000000)
    (ht : 1 ≤ T) (he : 0 < ε) (hu : ε ≤ 1)
    (hn : 600000000000*T/ε^5 ≤ (n : ℝ)) :
    ∃ y, a ≤ y ∧ y + T ≤ b ∧ (∀ x ∈ Icc y (y+T), Near D ε x) ∧
      (ε ≤ D.c → (∀ x ∈ Icc y (y+T), 0 < D.r x) ∨
        (∀ x ∈ Icc y (y+T), D.r x < 0)) :=
  passage hab hz (controlledOfEquations H) bound ht he hu hn

#print axioms speeds
#print axioms rates
#print axioms controlledOfEquations
#print axioms passageOfEquations

end PC3461.Projection.Passage
end
