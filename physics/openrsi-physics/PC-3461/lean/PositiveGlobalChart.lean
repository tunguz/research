import PositiveGlobalPull
import PositiveGlobalPair

/-! Pointwise pullback for arbitrary five-dimensional tangent vectors on
the open cylinder. Time and the Gaussian null radius are unchanged. -/
open Set Matrix BiaxialHorizon
set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section
namespace PC3461.PositiveGlobal
open PC3461.Bridge PC3461.Field LensTorus Polar Walk Orbit
variable {H : Type*} [TopologicalSpace H] [AddAction Torus H]
    {a : Data H} {d : Line.Model H} {k : Track a d} {Λ t : ℝ}

def tangent (g : Gauge k Λ) (t u : ℝ) (w : Vec) : Point :=
  (speed k t*u,angles g w 0,angles g w 1)

def GN (r dv dr F h γ : ℝ) := 2*dv*dr + r^2*F*dv^2 + 2*r*dv*h + γ

def normalized (D : OrbitData) (c x r dv dr : ℝ) (v : Point) :=
  GN r dv dr (D.g11 x / D.gamma x^2 - c/D.gamma x) (form D x v) (metric D x v v)

def proper (k : Track a d) (F t r dv dr u : ℝ) (w : Vec) :=
  GN r dv dr F (k.raw.radial t * u + dotProduct w (k.raw.beta t))
    (u^2 + dotProduct w (k.raw.H.gram t *ᵥ w))

variable (g : Gauge k Λ) (ht : t ∈ Ioo 0 k.L)
include g ht

theorem tangent_bijective : Function.Bijective (fun y : ℝ × Vec => tangent g t y.1 y.2) := by
  have sp := (speed_law g ht).2.1.ne'
  have hp := (half_pos g.regular.interval_nonempty).ne'
  have l : Function.Bijective (angles g) := by
    constructor
    · intro u v e
      have e0 := congrFun e 0
      have e1 := congrFun e 1
      simp only [angles,rod,Matrix.cons_val_zero,Matrix.cons_val_one] at e0 e1
      have z : g.M⁻¹ *ᵥ u = g.M⁻¹ *ᵥ v := by
        ext i
        fin_cases i
        · exact e0
        exact mul_left_cancel₀ hp e1
      exact (Polar.multiply g.orientation u).symm.trans
        ((congrArg (fun w => g.M *ᵥ w) z).trans (Polar.multiply g.orientation v))
    intro v
    let w := ![v 0,v 1 / half k.raw.b]
    refine ⟨g.M *ᵥ w,?_⟩
    rw [angles,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (g.orientation ▸ isUnit_one),one_mulVec]
    ext i
    fin_cases i <;> simp [rod,w]
    field_simp
  constructor
  · intro u v e
    apply Prod.ext
    · exact mul_left_cancel₀ sp (congrArg Prod.fst e)
    apply l.1
    ext i
    fin_cases i
    · exact congrArg (fun z : Point => z.2.1) e
    exact congrArg (fun z : Point => z.2.2) e
  rintro ⟨u,w,z⟩
  obtain ⟨v,hv⟩ := l.2 ![w,z]
  exact ⟨(u/speed k t,v),by simp [tangent,hv]; field_simp⟩

theorem metric_pull (u : ℝ) (w : Vec) :
    metric (profile g) (index k t) (tangent g t u w) (tangent g t u w) =
      u^2 + dotProduct w (k.raw.H.gram t *ᵥ w) := by
  have sp := (speed_law g ht).2.1.ne'
  rw [← (angular_pull g ht w).1,metric,(speed_law g ht).2.2]
  simp [tangent,OrbitData.axisNormSquared,OrbitData.gram,Matrix.mulVec_apply_eq_sum,
    dotProduct,Fin.sum_univ_two]
  field_simp
  ring

theorem form_pull (u : ℝ) (w : Vec) :
    form (profile g) (index k t) (tangent g t u w) =
      k.raw.radial t * u + dotProduct w (k.raw.beta t) := by
  rw [← (angular_pull g ht w).2,← radial_pull g ht]
  simp only [tangent,form,dotProduct,Fin.sum_univ_two]
  ring

theorem gaussian_pull (hl : 0 < Λ) (r dv dr u : ℝ) (w : Vec) :
    normalized (profile g) (charge g) (index k t) r dv dr (tangent g t u w) =
      proper k (Distance.coefficient Λ k.raw t) t r dv dr u w := by
  rw [normalized,form_pull g ht,metric_pull g ht,← scalar_pull g ht hl]
  rfl

#print axioms tangent_bijective
#print axioms metric_pull
#print axioms form_pull
#print axioms gaussian_pull
end PC3461.PositiveGlobal
end
