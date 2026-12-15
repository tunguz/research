import EvansRecenter

/- Finite polynomials with continuous dependence on the frequency. -/
noncomputable section
set_option autoImplicit false
namespace PC3461.Evans.Horizon
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

inductive PF : (Rate → ℝ → E) → Prop where
  | const (v : Rate → E) (hv : Continuous v) : PF (fun s _ => v s)
  | add {p q : Rate → ℝ → E} (hp : PF p) (hq : PF q) :
      PF (fun s t => p s t + q s t)
  | shift {p : Rate → ℝ → E} (hp : PF p) : PF (fun s t => t • p s t)

theorem PF.at_rate {p : Rate → ℝ → E} (hp : PF p) (s : Rate) :
    FinitePoly (p s) := by
  induction hp with
  | const => exact .const _
  | add _ _ hf hg => exact .add hf hg
  | shift _ hf => exact .shift hf

theorem PF.at_t {p : Rate → ℝ → E} (hp : PF p) (t : ℝ) : Continuous fun s => p s t := by
  induction hp with
  | const _ hv => exact hv
  | add _ _ hf hg => exact hf.add hg
  | shift _ hf => exact continuous_const.smul hf

#print axioms PF.at_rate
#print axioms PF.at_t
end PC3461.Evans.Horizon
