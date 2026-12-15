import EvansDefectEquation
import EvansOffShellLift
import EvansRecoverAll
import EvansKerrChart

/-! Both directions of the radial reduction for the ten functions in the
biaxial ansatz. The forward implication only needs one regular latitude
and one time. The converse covers the entire open chart. -/
open Matrix Set Finset
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace PC3461.Evans.Symbol

/-- Perturbation of the pulled-back Kerr metric in the five coordinates.
The equation uses the inverse and Christoffel symbols of the varied metric. -/
def kerrEquation (h : MetricField) (τ : ℝ) (p : Domain) : Prop :=
  ∀ i j, let F := fun ε : ℝ => Einstein (fun t q => kerrPullback q + ε • h t q) i j τ p
         F 0 = 0 ∧ HasDerivAt F 0 0

theorem kerr_equation_iff (h : MetricField) (τ : ℝ) (p : Domain) :
    kerrEquation h τ p ↔ linearized h τ p := by
  simp only [kerrEquation,linearized,kerr_background]

theorem equation_forces_system {u : ℝ} {J : ℝ → Jet} {E : ℝ → Fin 10 → ℝ}
    (hJ : offShell u J E) (τ : ℝ) (p : Domain) (hw : p.w = u) (hm : p.m = 1/2)
    (hv : kerrEquation (radialField u J) τ p) :
    E p.r = 0 ∧ constraintMatrix p.r u *ᵥ J p.r = 0 := by
  rw [kerr_equation_iff] at hv
  refine recover_all p hm _ _ fun i j => ?_
  have h := (off_linearization hJ τ p hw i j).unique (hv i j).2
  exact (mul_eq_zero.mp h).resolve_left (Real.exp_pos _).ne'

theorem full_equation_iff {u : ℝ} (hu : 0 < u) {J : ℝ → Jet} {E : ℝ → Fin 10 → ℝ}
    (hJ : offShell u J E) :
    (∀ τ (p : Domain), p.w = u → kerrEquation (radialField u J) τ p) ↔
      isRadial u J ∧ (∀ y : ℝ, 0 < y → constraintMatrix y u *ᵥ J y = 0) := by
  constructor
  · intro hv
    have hz (y : ℝ) (hy : 0 < y) : E y = 0 ∧ constraintMatrix y u *ᵥ J y = 0 := by
      let p : Domain := ⟨⟨y,u,1/2⟩,hy,hu,by constructor <;> norm_num⟩
      exact equation_forces_system hJ 0 p rfl rfl (hv 0 p rfl)
    exact ⟨(offShell_radial_iff hJ).mpr (fun y hy => (hz y hy).1),fun y hy => (hz y hy).2⟩
  · rintro ⟨hr,hc⟩ τ p hw
    exact (kerr_equation_iff _ τ p).mpr (radial_field_equation τ p hr hw (hc p.r p.hr))

def harmonicField (u : ℝ) (Q : ℝ → Fin 10 → ℝ) : MetricField :=
  fun τ p => Matrix.of fun i j => Real.exp (u*τ) * driver p (Q p.r) i j

theorem harmonicField_eq (u : ℝ) (Q : ℝ → Fin 10 → ℝ) :
    harmonicField u Q = radialField u (profileJet Q) := by
  funext τ p
  ext i j
  exact (profile_field u Q τ p i j).symm

/-- For arbitrary C² radial profiles Q, vacuum in all 25 components is
equivalent to the ten second-order equations and five constraints. -/
theorem einstein_iff {u : ℝ} (hu : 0 < u) {Q : ℝ → Fin 10 → ℝ}
    (hQ : ContDiffOn ℝ 2 Q (Ioi 0)) :
    (∀ τ (p : Domain), p.w = u → kerrEquation (harmonicField u Q) τ p) ↔
      (∀ y : ℝ, 0 < y → profileError u Q y = 0) ∧
      (∀ y : ℝ, 0 < y → constraintMatrix y u *ᵥ profileJet Q y = 0) := by
  have h := profile_offShell u hQ
  rw [harmonicField_eq,full_equation_iff hu h,offShell_radial_iff h]

#print axioms equation_forces_system
#print axioms full_equation_iff
#print axioms einstein_iff
end PC3461.Evans.Symbol
