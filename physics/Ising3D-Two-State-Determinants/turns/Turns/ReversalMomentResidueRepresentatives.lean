import Turns.ReversalMomentResidueCycle

/-!
# The cyclic multiplicity cancels the logarithmic divisor

At the first two weights only displacements with one or two active axes
can contribute. Each pattern occurs in a free orbit of length three.
The projected logarithm is invariant under this rotation, justifying
the reduction to the first one or two axes before taking residues.
-/
noncomputable section
namespace Turns.ReversalMoment.Cone
open PowerSeries
open AddMonoidAlgebra (single)

variable {K : Type*} [Field K] [CharZero K]

private def orbit (p : Ix → Prop) [DecidablePred p] (k d : ℕ) : Ph K →+ K :=
  representative p k d + representative (fun i => p (cycle i)) k d +
    representative (fun i => p (cycle (cycle i))) k d

omit [CharZero K] in
private theorem orbit_eq (p : Ix → Prop) [DecidablePred p] (k d : ℕ)
    {F : Ph K} (hF : rotate K F = F) :
    orbit p k d F = 3 * representative p k d F := by
  rw [orbit, AddMonoidHom.add_apply,AddMonoidHom.add_apply,
    ← rep_rotate (fun i => p (cycle i)),hF,← rep_rotate,hF]
  ring

private theorem cycle_val (i : Ix) : cycle i = (i.1,i.2.1,i.2.2.2.2,i.2.2.1,i.2.2.2.1) := rfl

omit [CharZero K] in
private theorem partition (i : Ix) (a : K) (k d : ℕ) (hw : i.1.toNat = d)
    (hc : 1 ≤ count i) (hc' : count i ≤ 2) :
    orbit oneActive k d (single i a) + orbit twoActive k d (single i a) =
      -(project (single i a)).coeff (-(k:ℤ)) := by
  simp only [orbit,AddMonoidHom.add_apply,representative_single,hw, true_and]
  simp only [
    oneActive,twoActive,cycle_val]
  unfold count at hc hc'
  by_cases h₁ : i.2.2.1 < 0 <;> by_cases h₂ : i.2.2.2.1 < 0 <;>
    by_cases h₃ : i.2.2.2.2 < 0 <;>
    simp only [← not_lt, h₁,h₂,h₃] at hc hc' ⊢ <;> first | omega | simp

private theorem weight_reps (x j q p e g b : K) (m k d : ℕ) (hk : 0 < k) (hd : d ≤ k+2) :
    let F := coeff m (logOf (symbol x j q p e g b))
    (weightPoly k F).coeff d = representative oneActive k d F + representative twoActive k d F := by
  let F := coeff m (logOf (symbol x j q p e g b))
  have hr : rotate K F = F := rotate_log _ _ _ _ _ _ _ _
  have hsum : ∑ i ∈ F.coeff.support, single i (F.coeff i) = F :=
    AddMonoidAlgebra.sum_coeff_single F
  change (weightPoly k F).coeff d = representative oneActive k d F + representative twoActive k d F
  apply mul_left_cancel₀ (by norm_num : (3:K) ≠ 0)
  rw [mul_add, ← orbit_eq _ _ _ hr, ← orbit_eq _ _ _ hr]
  conv_rhs => rw [← hsum,map_sum,map_sum,← Finset.sum_add_distrib]
  rw [weightPoly,Polynomial.finsetSum_coeff,Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i hi
  rw [Polynomial.coeff_monomial,Finsupp.single_apply]
  by_cases hw : i.1.toNat = d
  · rw [ite_eq_left hw]
    change 3 * (-1 / 3 * (project (single i (F.coeff i))).coeff (-(k:ℤ))) = _
    by_cases hn : (project (single i (F.coeff i))).coeff (-(k:ℤ)) = 0
    · simp [orbit,representative_single,hn]
    obtain ⟨hc,hw'⟩ := support hk hi hn
    rw [partition _ _ _ _ hw hc (by omega)]
    ring
  · simp [orbit,representative_single,hw]

theorem lower_rep (x j q p e g b : K) (m k : ℕ) (hk : 0 < k) :
    let F := coeff m (logOf (symbol x j q p e g b))
    (weightPoly k F).coeff (k+1) = representative oneActive k (k+1) F := by
  let F := coeff m (logOf (symbol x j q p e g b))
  have hpair : representative twoActive k (k+1) F = 0 := by
    have hsum : ∑ i ∈ F.coeff.support, single i (F.coeff i) = F :=
      AddMonoidAlgebra.sum_coeff_single F
    rw [← hsum,map_sum]
    refine Finset.sum_eq_zero ?_
    intro i hi
    rw [representative_single]
    split
    · rename_i h
      rw [neg_eq_zero]
      by_contra hn
      obtain ⟨hc,hw⟩ := support hk hi hn
      have : count i = 2 := by
        simp [count,h.2.1,h.2.2.1,not_lt_of_ge h.2.2.2]
      omega
    · rfl
  exact (weight_reps x j q p e g b m k (k+1) hk (by omega)).trans
    (by rw [hpair,add_zero])

theorem upper_rep (x j q p e g b : K) (m k : ℕ) (hk : 0 < k) :
    let F := coeff m (logOf (symbol x j q p e g b))
    (weightPoly k F).coeff (k+2) =
      representative oneActive k (k+2) F + representative twoActive k (k+2) F :=
  weight_reps x j q p e g b m k (k+2) hk le_rfl

end Turns.ReversalMoment.Cone
