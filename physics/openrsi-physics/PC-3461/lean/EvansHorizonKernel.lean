import EvansHorizonFlow
import EvansVolterra

/-! At the horizon, instantiate the normalized integral equation with
polynomial coefficient errors, polynomial residual and the concrete flow. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace PC3461.Evans.Horizon
open PC3461.Evans.Volterra

theorem envelope_pos : 0 < envelope := by
  have h : flow 0 0 ≠ 0 := by
    intro e
    have h0 := flow_start 0 ((fun _ => 1), (fun _ => 0))
    rw [e] at h0
    have h1 := congrArg (fun q : Jet => q.1 0) h0
    exact zero_ne_one h1
  exact (norm_pos_iff.mpr h).trans_le (flow_bound le_rfl le_rfl)

section
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ}

def seriesValue (C : Fin m → F) (x : J) : F :=
  ∑ j, x.val ^ j.val • C j

def mass (C : Fin m → F) : ℝ := ∑ j, ‖C j‖

def divided (f : J → ℝ) (C : Fin m → F) (x : J) : F :=
  (f x)⁻¹ • seriesValue C x

omit [NormedSpace ℝ F] in
theorem mass_nonneg (C : Fin m → F) : 0 ≤ mass C :=
  Finset.sum_nonneg (fun _ _ => norm_nonneg _)

theorem divided_cont {f : J → ℝ} (hf : Continuous f) (hf1 : ∀ x, 1 ≤ f x)
    (C : Fin m → F) : Continuous (divided f C) := by
  exact (hf.inv₀ (fun x => (zero_lt_one.trans_le (hf1 x)).ne')).smul
    (continuous_finsetSum _ (fun j _ => (continuous_subtype_val.pow j.val).smul continuous_const))

theorem divided_bound {f : J → ℝ} (hf : ∀ x, 1 ≤ f x) (C : Fin m → F) (x : J) :
    ‖divided f C x‖ ≤ mass C := by
  have h0 : 0 < f x := zero_lt_one.trans_le (hf x)
  rw [divided, norm_smul, Real.norm_of_nonneg (inv_pos.mpr h0).le]
  refine (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (hf x))).trans ?_
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro j _
  rw [norm_smul, Real.norm_of_nonneg (pow_nonneg x.property.1.le _)]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (pow_le_one₀ x.property.1.le x.property.2)

end

variable {k : ℝ} {f : J → ℝ} {m l : ℕ}

/-- C enumerates coefficients of (B−fM₀)/t and R those of the residual
divided by t^(n+2). The input weight degree is d=n+1. -/
def data (hk : 0 ≤ k) (n : ℕ) (hf : Continuous f) (hf1 : ∀ x, 1 ≤ f x)
    (C : Fin m → Jet →L[ℝ] Jet) (R : Fin l → Jet) : Input Jet where
  n := n
  K := envelope
  η := mass C
  ρ := mass R
  hK := envelope_pos
  hη := mass_nonneg C
  hρ := mass_nonneg R
  flow := flow k
  D := divided f C
  g := divided f R
  cFlow := flow_cont k
  cD := divided_cont hf hf1 C
  cg := divided_cont hf hf1 R
  bFlow := fun _ ht => flow_bound hk ht
  bD := divided_bound hf1 C
  bg := divided_bound hf1 R

theorem horizon_remainder (hk : 0 ≤ k) (n : ℕ) {v : ℝ} (hv : 0 < v)
    (hf : Continuous f) (hf1 : ∀ x, 1 ≤ f x)
    (C : Fin m → Jet →L[ℝ] Jet) (R : Fin l → Jet)
    (small : mass C < ((n : ℝ) + 1) * v / envelope) :
    ∃! w : Space Jet, (∀ t, w t = ((data hk n hf hf1 C R).horizon hv).integral w t) ∧
      ‖w‖ ≤ mass R / (((n : ℝ) + 1) * v / envelope - mass C) :=
  (data hk n hf hf1 C R).horizon_solution hv small

#print axioms envelope_pos
#print axioms divided_bound
#print axioms horizon_remainder

end PC3461.Evans.Horizon
