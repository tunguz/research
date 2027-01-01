import PerBase

/-!
An increment bound on a window passes to larger graphs by summing over
exterior spins. The two choices of each removed spin have the same
prefactor before and after the local increment.
-/

noncomputable section
namespace Ising3D.Per

open ConstructiveQFT.Model.Ising3D.ScalingLimit.DSS
open scoped Classical

private theorem part_relabel {V W : Type} [Fintype V] [Fintype W]
    {K : V → V → ℝ} {J : W → W → ℝ} (e : W ≃ V)
    (hJ : ∀ i j, K (e i) (e j) = J i j) (g : V → ℝ) :
    part K g = part J (g ∘ e) := by
  let F : (V → Bool) ≃ (W → Bool) := Equiv.arrowCongr e.symm (Equiv.refl Bool)
  unfold part
  rw [← F.sum_comp (mass J (g ∘ e))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  unfold mass hamiltonian
  congr 2
  · rw [← e.sum_comp (fun i => ∑ j, K i j * sgn (σ i) * sgn (σ j))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← e.sum_comp (fun j => K (e i) j * sgn (σ (e i)) * sgn (σ j))]
    exact Finset.sum_congr rfl fun j _ => by rw [hJ]; rfl
  · exact (e.sum_comp (fun i => g i * sgn (σ i))).symm

/-- An inequality valid for all possible fields near the boundary survives
conditioning on the exterior of an embedded induced subgraph. -/
theorem part_le_of_induced {V W : Type} [Fintype V] [Fintype W]
    {K : V → V → ℝ} {J : W → W → ℝ} (e : W ↪ V)
    (hJ : ∀ i j, K (e i) (e j) = J i j) (P : W → Prop)
    (hcut : ∀ i, P i → ∀ v, v ∉ Set.range e → K v (e i) + K (e i) v = 0)
    (g a : V → ℝ) (h d : W → ℝ) (he : ∀ i, P i → g (e i) = h i)
    (ha : ∀ i, a (e i) = d i) (ho : ∀ v, v ∉ Set.range e → a v = 0)
    (A B : ℝ) (hb : ∀ f, (∀ i, P i → f i = h i) → A * part J (f + d) ≤ B * part J f) :
    A * part K (g + a) ≤ B * part K g := by
  generalize hn : Fintype.card V = n
  induction n using Nat.strong_induction_on generalizing V with
  | ind n ih =>
    by_cases hall : Function.Surjective e
    · let E := Equiv.ofBijective e ⟨e.injective, hall⟩
      have eq : (g + a) ∘ E = g ∘ E + d := by
        funext i
        exact congrArg (g (e i) + ·) (ha i)
      rw [part_relabel E hJ, part_relabel E hJ, eq]
      exact hb _ he
    obtain ⟨v, hv⟩ := not_forall.mp hall
    have hne (i : W) : e i ≠ v := fun hi => hv ⟨i, hi⟩
    let e' : W ↪ {j : V // j ≠ v} :=
      ⟨fun i => ⟨e i, hne i⟩, fun _ _ hi => e.injective (congrArg Subtype.val hi)⟩
    have hsmall : Fintype.card {j : V // j ≠ v} < n := by
      rw [← hn]
      exact Fintype.card_subtype_lt (x := v) (by simp)
    have hfar (u : {j : V // j ≠ v}) (hu : u ∉ Set.range e') : u.val ∉ Set.range e := by
      rintro ⟨i, hi⟩
      exact hu ⟨i, Subtype.ext hi⟩
    let a' : {j : V // j ≠ v} → ℝ := fun u => a u.val
    have hp (b : Bool) : A * pinPart K (g + a) v b ≤ B * pinPart K g v b := by
      have field : removedField K (g + a) v b = removedField K g v b + a' := by
        funext u
        simp only [removedField, Pi.add_apply, a', add_right_comm]
      have hrec := ih _ hsmall (K := removedCoupling K v) e' (fun i j => hJ i j)
        (fun i hpi u hu => hcut i hpi u.val (hfar _ hu)) (removedField K g v b) a'
        (fun i hpi => by
          change g (e i) + (K v (e i) + K (e i) v) * sgn b = h i
          rw [he i hpi, hcut i hpi v hv, zero_mul, add_zero])
        ha (fun u hu => ho _ (hfar u hu)) rfl
      unfold pinPart
      rw [field, Pi.add_apply, ho v hv, add_zero, mul_left_comm A, mul_left_comm B]
      exact mul_le_mul_of_nonneg_left hrec (Real.exp_pos _).le
    rw [part_split K (g + a) v, part_split K g v, mul_add, mul_add]
    exact add_le_add (hp true) (hp false)

end Ising3D.Per
end
