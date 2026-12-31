import Turns.ReversalPolesOldValid
import Turns.ReversalPolesOldWave
import Turns.ReversalStraightMarkRows
import Turns.ReversalStraightTaylorBlock

/-! # Contracting the transformed jet into active moments and passive waves

At every fixed exponent the only support of a passive wave is the
half-degree of its phase. Thus a single coefficient of a product
of three ordinary series computes the whole marked contraction.
-/
noncomputable section
namespace Turns.Reversal.Straight.Flux
open Infinity Infinity.Jet Finset PowerSeries ProjectionMoments

private theorem wave_axis {m : ℕ} {u : Index} {a : Extra} (h : Valid m u)
    (hp : (∏ i, phaseWeight m u a i : ℤ) ≠ 0) (i : Fin 3) :
    u (wi i) = 2 * (if i.val < m then 0 else a i) := by
  have hh := h i
  by_cases hi : i.val < m
  · rw [ite_eq_left hi,mul_zero]
    simpa only [hi,ite_true] using hh
  · rw [ite_eq_right hi]
    by_contra he
    apply hp
    apply prod_eq_zero (mem_univ i)
    rw [phaseWeight,ite_eq_right hi,ite_eq_right he]

theorem wave_eq {m : ℕ} {u : Index} {a : Extra} (h : Valid m u)
    (hp : (∏ i, phaseWeight m u a i : ℤ) ≠ 0) :
    2 * waveCount m a = ∑ j, u (wi j) := by
  rw [waveCount,mul_sum]
  exact sum_congr rfl fun i _ => (wave_axis h hp i).symm

theorem wave_half {m : ℕ} {u : Index} {a : Extra} (h : Valid m u)
    (hp : (∏ i, phaseWeight m u a i : ℤ) ≠ 0) :
    waveCount m a = ∑ j, u (wi j)/2 := by
  refine sum_congr rfl fun i _ => ?_
  rw [wave_axis h hp i]
  omega

theorem wave_even {m : ℕ} {u : Index} {a : Extra} (h : Valid m u)
    (hp : (∏ i, phaseWeight m u a i : ℤ) ≠ 0) (i : Fin 3) :
    Even (u (wi i)) := by
  rw [wave_axis h hp i,two_mul]
  exact ⟨_, rfl⟩

variable {K : Type*} [CommRing K]

private theorem active_filter (m : ℕ) (u : Index) (h : Valid m u) (r : ℕ)
    (d : Exp) (hle : r + (∑ j, u (wi j)/2) ≤ d 5) :
    (∑ a ∈ window d, if activeCount m a = r then ((∏ j, phaseWeight m u a j : ℤ):K)
      else 0) =
    ∑ a ∈ block (r + ∑ j, u (wi j)/2), ((∏ j, phaseWeight m u a j : ℤ):K) := by
  have hs : block (r + ∑ j, u (wi j)/2) ⊆ window d := by
    intro a ha
    rw [mem_block] at ha
    rw [window,mem_Iic]
    exact fun i => (single_le_sum (f:=a) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans
      (ha.le.trans hle)
  have he : ∀ a : Extra, (∏ j, phaseWeight m u a j : ℤ) ≠ 0 →
      (activeCount m a = r ↔ a ∈ block (r + ∑ j, u (wi j)/2)) := by
    intro a hp
    rw [mem_block,← count m a,wave_half h hp]
    omega
  have hs' (a : Extra) (_ : a ∈ window d) (ha : a ∉ block (r + ∑ j, u (wi j)/2)) :
      (if activeCount m a = r then ((∏ j, phaseWeight m u a j : ℤ):K) else 0) = 0 := by
    by_cases hp : (∏ j, phaseWeight m u a j : ℤ) = 0
    · simp [hp]
    exact ite_eq_right (fun hh => ha ((he a hp).mp hh))
  rw [← sum_subset hs hs']
  refine sum_congr rfl fun a ha => ?_
  by_cases hp : (∏ j, phaseWeight m u a j : ℤ) = 0
  · simp [hp]
  exact ite_eq_left ((he a hp).mpr ha)


private def branch (K : Type*) [CommRing K] (m : ℕ) (u : Index) (j : Fin 3) : K⟦X⟧ :=
  if j.val < m then xi K ((u (vi j):ℤ)-u (zi j)) else 1

private theorem branch_eq (m : ℕ) (u : Index) :
    ∏ j, branch K m u j = Mark.Projection.kernel K m (pitch u) := by
  rw [Fin.prod_univ_three]
  simp [branch,Mark.Projection.kernel,pitch,Nat.lt_iff_add_one_le]

private def activeSlice (K : Type*) [CommRing K] (m : ℕ) (u : Index) (j : Fin 3) : K⟦X⟧ :=
  branch K m u j * (C (central (u (wi j)) : K) * X^(u (wi j)/2))

private theorem activeSlice_coeff (m : ℕ) (u : Index) (h : Valid m u) (a : Extra) (j : Fin 3) :
    coeff (a j) (activeSlice K m u j) = (phaseWeight m u a j : K) := by
  rw [activeSlice,branch,phaseWeight]
  by_cases hj : j.val < m
  · have hh := h j
    rw [ite_eq_left hj] at hh
    rw [ite_eq_left hj,ite_eq_left hj,hh]
    simpa [central,Pole.channel,hj] using
      (Pole.channel_coeff (K:=K) m j ((u (vi j):ℤ)-u (zi j)) (a j))
  · rw [ite_eq_right hj,ite_eq_right hj,one_mul,coeff_C_mul,coeff_X_pow,central]
    by_cases he : u (wi j) = 2 * a j
    · simp [he]
    · split_ifs <;> first | omega | simp

theorem kernel_central (m : ℕ) (u : Index) (h : Valid m u) (r : ℕ)
    (d : Exp) (hle : r + (∑ j, u (wi j)/2) ≤ d 5) :
    (∑ a ∈ window d, if activeCount m a = r then ((∏ j, phaseWeight m u a j : ℤ):K)
      else 0) =
    coeff r (Mark.Projection.kernel K m (pitch u)) * ∏ j, (central (u (wi j)) : K) := by
  rw [active_filter m u h r d hle]
  have hs (n : ℕ) : coeff n (∏ j, activeSlice K m u j) =
      ∑ a ∈ block n, ((∏ j, phaseWeight m u a j : ℤ):K) := by
    rw [coeff_prod]
    refine sum_equiv Finsupp.equivFunOnFinite (fun t => ?_) (fun t _ => ?_)
    · rw [mem_finsuppAntidiag, mem_block, and_iff_left (subset_univ _)]
      rfl
    · rw [Int.cast_prod]
      exact prod_congr rfl fun i _ =>
        activeSlice_coeff m u h (Finsupp.equivFunOnFinite t) i
  rw [←hs]
  simp only [activeSlice,prod_mul_distrib,←map_prod,Finset.prod_pow_eq_pow_sum,branch_eq]
  rw [←mul_assoc,coeff_mul_X_pow,coeff_mul_C]


theorem kernel_apply (m : ℕ) (u : Index) (h : Valid m u) (r : ℕ)
    (d : Exp) (hle : r + (∑ j, u (wi j)/2) ≤ d 5) :
    (∑ a ∈ window d, if activeCount m a = r then ((∏ j, phaseWeight m u a j : ℤ):K)
      else 0) =
    if ∀ j, Even (u (wi j)) then
      coeff r (Mark.Projection.kernel K m (pitch u)) *
        ∏ j, ((u (wi j)).choose (u (wi j)/2):K)
    else 0 := by
  rw [kernel_central m u h r d hle]
  split
  · rename_i he
    congr 1
    apply prod_congr rfl
    intro j _
    rw [central,ite_eq_left (Nat.even_iff.mp (he j))]
  · rename_i ho
    push Not at ho
    obtain ⟨j,hj⟩ := ho
    rw [prod_eq_zero (mem_univ j) (by simp [central,←Nat.even_iff,hj]),mul_zero]

end Turns.Reversal.Straight.Flux
