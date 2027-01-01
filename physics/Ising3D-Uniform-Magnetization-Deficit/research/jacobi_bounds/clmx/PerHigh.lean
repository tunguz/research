import PerBase

/-! The all-plus configuration determines the large-field pressure on every
finite periodic cube. This limit is taken at fixed side length. -/
noncomputable section
namespace Ising3D.Per
open ConstructiveQFT.Model.Ising3D.ScalingLimit DSS Filter Topology

variable {n : ℕ} [NeZero n]

private theorem plusEnergy (n : ℕ) [NeZero n] :
    hamiltonian (J n) 0 (fun _ => true) = (n : ℝ)^3 * (3 * criticalBeta) := by
  have hs (x : T n) : ∑ y, J n x y = 3 * criticalBeta := by
    unfold J
    rw [Finset.sum_comm]
    simp
  simp [hamiltonian, sgn, hs]

private theorem spinSum_lt {σ : T n → Bool} (hne : σ ≠ fun _ => true) :
    ∑ x, sgn (σ x) < (n : ℝ)^3 := by
  obtain ⟨x,hx⟩ : ∃ x, σ x ≠ true := by
    by_contra! h
    exact hne (funext h)
  have hlt : ∑ y, sgn (σ y) < ∑ _y : T n, (1 : ℝ) := by
    refine Finset.sum_lt_sum (fun i _ => ?_) ⟨x, Finset.mem_univ _, ?_⟩
    · cases h : σ i <;> norm_num [sgn]
    · norm_num [sgn, hx]
  simpa [card_T] using hlt

private theorem scaledMass (σ : T n → Bool) :
    Tendsto (fun h : ℝ => mass (J n) (fun _ => h) σ / Real.exp (h * (n : ℝ)^3)) atTop
      (𝓝 (if σ = (fun _ => true) then Real.exp ((n : ℝ)^3 * (3 * criticalBeta)) else 0)) := by
  have heq (h : ℝ) : mass (J n) (fun _ => h) σ / Real.exp (h * (n : ℝ)^3) =
      Real.exp (hamiltonian (J n) 0 σ) * Real.exp (h * ((∑ x, sgn (σ x)) - (n : ℝ)^3)) := by
    rw [mass, ← Real.exp_sub, ← Real.exp_add]
    simp [hamiltonian, mul_sub, Finset.mul_sum, add_sub_assoc]
  simp_rw [heq]
  split
  next he =>
    subst σ
    simp [plusEnergy, sgn]
  next hne =>
    have hlim := Real.tendsto_exp_atBot.comp
      (tendsto_id.atTop_mul_const_of_neg (sub_neg.mpr (spinSum_lt hne)))
    simpa [Function.comp_def] using hlim.const_mul (Real.exp (hamiltonian (J n) 0 σ))

/-- At fixed volume each site contributes exactly three fully aligned bonds. -/
theorem high (n : ℕ) [NeZero n] :
    Tendsto (fun h : ℝ => pres n h - h) atTop (𝓝 (3 * criticalBeta)) := by
  have hz : Tendsto (fun h : ℝ => Z n h / Real.exp (h * (n : ℝ)^3)) atTop
      (𝓝 (Real.exp ((n : ℝ)^3 * (3 * criticalBeta)))) := by
    -- Match the classical configuration enumeration used by DSS.part.
    let _ : DecidableEq (T n) := Classical.typeDecidableEq _
    have hsum := tendsto_finsetSum Finset.univ
      (f := fun (σ : T n → Bool) (h : ℝ) => mass (J n) (fun _ => h) σ / Real.exp (h * (n : ℝ)^3))
      (a := fun σ => if σ = (fun _ => true) then Real.exp ((n : ℝ)^3 * (3 * criticalBeta)) else 0)
      (fun σ _ => scaledMass σ)
    simp only [← Finset.sum_div, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hsum
    unfold Z part
    exact hsum
  have hn : (n : ℝ)^3 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne n))
  have hlog := (hz.log (Real.exp_ne_zero _)).div_const ((n : ℝ)^3)
  rw [Real.log_exp, mul_div_cancel_left₀ _ hn] at hlog
  refine hlog.congr' (Eventually.of_forall fun h => ?_)
  have hp : 0 < Z n h := part_pos _ _
  rw [Real.log_div hp.ne' (Real.exp_ne_zero _), Real.log_exp, sub_div,
    mul_div_cancel_right₀ _ hn]
  rfl

end Ising3D.Per
