import EvansParameter

/-! Operations preserving finite degree and continuous frequency dependence. -/
noncomputable section
set_option autoImplicit false
namespace PC3461.Evans.Horizon
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem PF.tail {p : Rate → ℝ → E} (hp : PF p) :
    ∃ q : Rate → ℝ → E, PF q ∧ ∀ s t, p s t = p s 0 + t • q s t := by
  induction hp with
  | const v hv => exact ⟨_, .const (fun _ => 0) continuous_const, by simp⟩
  | add _ _ h g =>
    obtain ⟨a,ha,ea⟩ := h
    obtain ⟨b,hb,eb⟩ := g
    refine ⟨_, ha.add hb, fun s t => ?_⟩
    dsimp only
    rw [ea s t, eb s t, smul_add]
    abel
  | shift h => exact ⟨_, h, by simp⟩

theorem PF.smul_const {f : Rate → ℝ → ℝ} (hf : PF f) {v : Rate → E} (hv : Continuous v) :
    PF (fun s t => f s t • v s) := by
  induction hf with
  | const a ha => exact .const _ (ha.smul hv)
  | add _ _ h g => simpa only [add_smul] using h.add g
  | shift _ h => simpa only [smul_eq_mul, smul_smul] using h.shift

theorem PF.apply_const {f : Rate → ℝ → E →L[ℝ] E} (hf : PF f)
    {v : Rate → E} (hv : Continuous v) : PF (fun s t => f s t (v s)) := by
  induction hf with
  | const a ha => exact .const _ (ha.clm_apply hv)
  | add _ _ h g => exact h.add g
  | shift _ h => exact h.shift

theorem PF.power (n : ℕ) {v : Rate → E} (hv : Continuous v) :
    PF (fun s t => t^n • v s) := by
  induction n with
  | zero => simpa using PF.const v hv
  | succ n ih => simpa only [pow_succ', mul_smul] using ih.shift

theorem PF.sum {ι : Type} (s : Finset ι) (g : ι → Rate → ℝ → E)
    (h : ∀ i, PF (g i)) : PF (fun x t => ∑ i ∈ s, g i x t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using PF.const (fun _ => (0 : E)) continuous_const
  | @insert a s ha ih => simpa only [Finset.sum_insert ha] using (h a).add ih

theorem PF.poly {m : ℕ} {v : Rate → Fin m → E} (hv : ∀ i, Continuous fun s => v s i) :
    PF (fun s => Horizon.poly (v s)) :=
  PF.sum Finset.univ (fun i s t => t^i.val • v s i) (fun i => PF.power _ (hv i))

#print axioms PF.tail
#print axioms PF.poly
end PC3461.Evans.Horizon
