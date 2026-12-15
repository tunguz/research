import EvansWeighted
import EvansHorizonJet
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! Algebra of the singular remainder at every subsequent order.
Keep the denominator outside the polynomial, so division by the new
factor of t is exact. The singular series need never converge. -/
open Set
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace PC3461.Evans.Horizon

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

inductive FinitePoly : (ℝ → E) → Prop where
  | const (v : E) : FinitePoly (fun _ => v)
  | add {p q : ℝ → E} (hp : FinitePoly p) (hq : FinitePoly q) :
      FinitePoly (fun t => p t + q t)
  | shift {p : ℝ → E} (hp : FinitePoly p) : FinitePoly (fun t => t • p t)

theorem FinitePoly.smooth {p : ℝ → E} (hp : FinitePoly p) :
    ContDiff ℝ ∞ p := by
  induction hp with
  | const => exact contDiff_const
  | add _ _ h g => exact h.add g
  | shift _ h => exact contDiff_id.smul h

theorem FinitePoly.tail {p : ℝ → E} (hp : FinitePoly p) :
    ∃ q : ℝ → E, FinitePoly q ∧ ∀ t, p t = p 0 + t • q t := by
  induction hp with
  | const v => exact ⟨_, .const 0, by simp⟩
  | add _ _ h g =>
    obtain ⟨a,ha,ea⟩ := h
    obtain ⟨b,hb,eb⟩ := g
    refine ⟨_, ha.add hb, fun t => ?_⟩
    dsimp only
    rw [ea t, eb t, smul_add]
    abel
  | shift h => exact ⟨_, h, by simp⟩

theorem FinitePoly.smul_const {f : ℝ → ℝ} (hf : FinitePoly f) (v : E) :
    FinitePoly (fun t => f t • v) := by
  induction hf with
  | const a => exact .const _
  | add _ _ h g => simpa only [add_smul] using h.add g
  | shift _ h => simpa only [smul_eq_mul, smul_smul] using h.shift

theorem FinitePoly.apply_const {f : ℝ → E →L[ℝ] E} (hf : FinitePoly f) (v : E) :
    FinitePoly (fun t => f t v) := by
  induction hf with
  | const => exact .const _
  | add _ _ h g => exact h.add g
  | shift _ h => exact h.shift

theorem FinitePoly.power (n : ℕ) (v : E) : FinitePoly (fun t => t^n • v) := by
  induction n with
  | zero => simpa using FinitePoly.const v
  | succ n ih => simpa only [pow_succ', mul_smul] using ih.shift

theorem FinitePoly.sum {ι : Type} (s : Finset ι) (g : ι → ℝ → E)
    (h : ∀ i, FinitePoly (g i)) : FinitePoly (fun t => ∑ i ∈ s, g i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using FinitePoly.const (0 : E)
  | @insert a s ha ih => simpa only [Finset.sum_insert ha] using (h a).add ih

def poly {m : ℕ} (v : Fin m → E) (t : ℝ) : E := ∑ i, t^i.val • v i

theorem finite_poly {m : ℕ} (v : Fin m → E) : FinitePoly (poly v) :=
  FinitePoly.sum Finset.univ (fun i t => t^i.val • v i) (fun _ => FinitePoly.power _ _)
end

/-- Coefficients for radius · t² Y' = -K Y + t C(t) Y / f(t). -/
structure Irregular where
  k : ℝ
  hk : 0 < k
  f : ℝ → ℝ
  hf : FinitePoly f
  hf0 : f 0 = 1
  hf1 : ∀ t ∈ Ioo (0:ℝ) 1, 1 ≤ f t
  C : ℝ → Jet →L[ℝ] Jet
  hC : FinitePoly C
  hC0 : C 0 = radius • conj (cl (M₁ k))
  hnorm : ∀ t ∈ Ioo (0:ℝ) 1, ‖(f t)⁻¹ • C t‖ ≤ budget .inner

namespace Irregular
variable (S : Irregular)

def pr := conj (cl P)
def invK (k : ℝ) := conj (cl (W k))

theorem pr_sq (x : Jet) : pr (pr x) = pr x := by
  simp only [pr, conj, ContinuousLinearMap.comp_apply, scale_inv]
  exact congrArg (scale (fun i => (weights i)⁻¹)) (P_sq _)

theorem pr_ker (k : ℝ) (x : Jet) : scaledK k (pr x) = 0 := by
  simp only [scaledK, pr, conj, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_coe,
    scale_inv]
  change scale _ (K k (P _)) = 0
  rw [K_P, map_zero]

theorem inverse (x : Jet) : scaledK S.k (invK S.k x) = x - pr x := by
  simp only [scaledK, invK, pr, conj, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_coe,
    scale_inv]
  change scale _ (K S.k (W S.k _)) = _
  rw [K_W S.hk.ne', map_sub, inv_scale]
  rfl

theorem project (x : Jet) : pr (S.C 0 (pr x)) = 0 := by
  rw [S.hC0]
  simp only [pr, conj, ContinuousLinearMap.comp_apply, smul_apply, map_smul, scale_inv]
  change radius • scale _ (P (M₁ S.k (P _))) = 0
  rw [P_M_P, map_zero, smul_zero]

/-- Two coefficients suffice to kill the next obstruction. The first
lies in the stationary subspace, the other in its complement. -/
theorem pair {d : ℕ} (hd : 0 < d) (r : Jet) :
    ∃ u w : Jet, scaledK S.k u = 0 ∧
      S.C 0 u + r = scaledK S.k w + (radius*d) • u := by
  let a := radius * (d:ℝ)
  have ha : 0 < a := mul_pos radius_pos (by exact_mod_cast hd)
  let u := a⁻¹ • pr r
  have hu : scaledK S.k u = 0 := by unfold u; rw [map_smul, pr_ker, smul_zero]
  let y := S.C 0 u + r
  have hy : pr y = a • u := by
    unfold y u
    rw [map_add, map_smul, map_smul, S.project, smul_zero, zero_add, smul_inv_smul₀ ha.ne']
  exact ⟨u, invK S.k y, hu, by rw [S.inverse, hy, sub_add_cancel]⟩

/-- The bracket after removing the common factor t^(d+1) has zero
constant term. This identity uses no differentiability assumptions. -/
theorem higher {d : ℕ} (hd : 0 < d) {R : ℝ → Jet} (hR : FinitePoly R) :
    ∃ (u w : Jet) (G : ℝ → Jet), FinitePoly G ∧ scaledK S.k u = 0 ∧
      ∀ t, t • G t = S.C t u + R t +
        S.f t • (-(scaledK S.k w + (radius*d) • u)) +
        t • (S.C t w + S.f t • (-((radius*((d:ℝ)+1)) • w))) := by
  obtain ⟨u,w,hu,h⟩ := S.pair hd (R 0)
  have hf := (((S.hC.apply_const u).add hR).add
    (S.hf.smul_const (-(scaledK S.k w + (radius*d) • u)))).add
    (((S.hC.apply_const w).add (S.hf.smul_const (-((radius*((d:ℝ)+1)) • w)))).shift)
  obtain ⟨G,hG,e⟩ := hf.tail
  refine ⟨u,w,G,hG,hu,fun t => ?_⟩
  simpa only [S.hf0, one_smul, zero_smul, h, add_neg_cancel, zero_add] using (e t).symm

#print axioms Irregular.pair
#print axioms Irregular.higher
end Irregular
end PC3461.Evans.Horizon
