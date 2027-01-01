import PerNumerator

/-!
The two sheets can be parametrized by a first spin and a disagreement
indicator. On edges with unequal indicators the contributions cancel.
With equal indicators the coupling doubles, with a possible minus sign
on the disagreement subgraph. The uniform field cancels there.
-/
noncomputable section
namespace Ising3D.Per
open ConstructiveQFT.Model.Ising3D.ScalingLimit DSS FiniteSpin

variable {V : Type} [Fintype V] [DecidableEq V]

private def repSpin (d σ : V → Bool) (x : V × Bool) : Bool :=
  if x.2 && d x.1 then !(σ x.1) else σ x.1

private def repEquiv (V : Type) : ((V → Bool) × (V → Bool)) ≃ (V × Bool → Bool) where
  toFun p := repSpin p.1 p.2
  invFun τ := (fun x => Bool.xor (τ (x, false)) (τ (x, true)), fun x => τ (x, false))
  left_inv := by
    rintro ⟨d, σ⟩
    apply Prod.ext
    · funext x
      cases hd : d x <;> cases hs : σ x <;> simp [repSpin, hd, hs]
    · rfl
  right_inv := by
    intro τ
    funext ⟨x, b⟩
    cases b <;> cases hf : τ (x, false) <;> cases ht : τ (x, true) <;>
      simp [repSpin, hf, ht]

private def coverTerm (shift : V → Fin 3 → V) : (V × Fin 3) ⊕ V → V → ℕ
  | .inl (x, i) => Pi.single x 1 + Pi.single (shift x i) 1
  | .inr x => Pi.single x 1

private def coverCoeff (shift : V → Fin 3 → V) (twist : V → Fin 3 → Bool)
    (h : ℝ) (d : V → Bool) : (V × Fin 3) ⊕ V → ℝ
  | .inl (x,i) =>
    if d x = d (shift x i) then
      if d x && twist x i then -(2 * criticalBeta) else 2 * criticalBeta
    else 0
  | .inr x => if d x then 0 else 2 * h

omit [Fintype V] [DecidableEq V] in
private theorem coverCoeff_abs (shift : V → Fin 3 → V) (twist : V → Fin 3 → Bool)
    {h : ℝ} (hh : 0 ≤ h) (d : V → Bool) (e : (V × Fin 3) ⊕ V) :
    |coverCoeff shift twist h d e| = coverCoeff shift (fun _ _ => false) h d e := by
  rcases e with ⟨x, i⟩ | x
  · have hp : 0 ≤ 2 * criticalBeta := mul_nonneg (by norm_num) criticalBeta_nonneg
    simp only [coverCoeff, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> simp [abs_of_nonneg hp]
  · have hp : 0 ≤ 2 * h := by positivity
    simp only [coverCoeff]
    split <;> simp [abs_of_nonneg hp]

private theorem spin_neg (b : Bool) : sgn (!b) = -sgn b := by
  cases b <;> simp [sgn]

private theorem monomial_at (x : V) (σ : V → Bool) :
    monomial (Pi.single x 1) σ = sgn (σ x) := by
  rw [monomial, Finset.prod_eq_single x]
  · simp [FiniteSpin.sign, sgn]
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · simp

private theorem cover_edge (shift : V → Fin 3 → V) (twist : V → Fin 3 → Bool)
    (h : ℝ) (d σ : V → Bool) (x : V) (i : Fin 3) :
    (∑ b : Bool, criticalBeta * sgn (repSpin d σ (x,b)) *
       sgn (repSpin d σ (liftShift shift twist (x,b) i))) =
      coverCoeff shift twist h d (.inl (x,i)) * monomial (coverTerm shift (.inl (x,i))) σ := by
  rw [Fintype.sum_bool]
  cases hd : d x <;> cases he : d (shift x i) <;> cases ht : twist x i <;>
    simp [repSpin, liftShift, coverCoeff, coverTerm, monomial_add, monomial_at,
      hd, he, ht, spin_neg] <;> ring

private theorem cover_vertex (shift : V → Fin 3 → V) (twist : V → Fin 3 → Bool)
    (h : ℝ) (d σ : V → Bool) (x : V) :
    (∑ b : Bool, h * sgn (repSpin d σ (x,b))) =
      coverCoeff shift twist h d (.inr x) * monomial (coverTerm shift (.inr x)) σ := by
  rw [Fintype.sum_bool]
  cases hd : d x <;> simp [repSpin, coverCoeff, coverTerm, monomial_at, hd, spin_neg]; ring

private theorem cover_sum (shift : V → Fin 3 → V) (twist : V → Fin 3 → Bool) (h : ℝ) :
    bondZ (liftShift shift twist) h = ∑ d : V → Bool,
      numerator Finset.univ (coverTerm shift) (coverCoeff shift twist h d) 0 := by
  unfold bondZ
  rw [← Equiv.sum_comp (repEquiv V), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun d _ => ?_
  unfold numerator
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [monomial_zero, mul_one, boltzmann, Fintype.sum_sum_type,
    Fintype.sum_prod_type]
  apply congrArg Real.exp
  apply congrArg₂ (· + ·)
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => cover_edge shift twist h d σ x i
  · exact Finset.sum_congr rfl fun x _ => cover_vertex shift twist h d σ x

private def pairEquiv (V : Type) : ((V → Bool) × (V → Bool)) ≃ (V × Bool → Bool) where
  toFun p x := if x.2 then p.1 x.1 else p.2 x.1
  invFun τ := (fun x => τ (x, true), fun x => τ (x, false))
  left_inv := by intro p; rfl
  right_inv := by
    intro τ
    funext ⟨x, b⟩
    cases b <;> rfl

private theorem trivial_cover (shift : V → Fin 3 → V) (h : ℝ) :
    bondZ (liftShift shift (fun _ _ => false)) h = bondZ shift h ^ 2 := by
  unfold bondZ
  rw [← Equiv.sum_comp (pairEquiv V), Fintype.sum_prod_type, sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
  rw [← Real.exp_add]
  apply congrArg Real.exp
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, liftShift, pairEquiv,
    Equiv.coe_fn_mk, Bool.xor_false, Bool.false_eq_true, ↓reduceIte, Finset.sum_add_distrib]
  ring

private theorem bondZ_neg (shift : V → Fin 3 → V) (h : ℝ) :
    bondZ shift (-h) = bondZ shift h := by
  have hf : Function.Involutive (fun (σ : V → Bool) x => !(σ x)) := by
    intro σ
    funext x
    simp
  unfold bondZ
  refine Fintype.sum_bijective _ hf.bijective _ _ fun σ => ?_
  simp only [spin_neg, mul_neg, neg_mul, neg_neg]

/-- Any pattern of crossed bonds on the two-sheet lift gives a partition
sum at most that of two independent copies. For a negative homogeneous
field, spin inversion reduces the claim to its positive counterpart. -/
theorem lift_le (shift : V → Fin 3 → V) (twist : V → Fin 3 → Bool) (h : ℝ) :
    bondZ (liftShift shift twist) h ≤ bondZ shift h ^ 2 := by
  suffices aux : ∀ a : ℝ, 0 ≤ a → bondZ (liftShift shift twist) a ≤ bondZ shift a ^ 2 by
    rcases le_total 0 h with hp | hn
    · exact aux h hp
    · simpa only [bondZ_neg] using aux (-h) (neg_nonneg.mpr hn)
  intro a ha
  rw [← trivial_cover, cover_sum, cover_sum]
  refine Finset.sum_le_sum fun d _ => ?_
  exact (le_abs_self _).trans (numerator_bound _ _ _ _
    (fun e _ => coverCoeff_abs shift twist ha d e) 0)

end Ising3D.Per
