import Turns.ReversalStraightGrowthRows

/-!
# The unique possible extra moment on the top face

Active axes contribute no powers of ρ on this face. Each inactive
axis prescribes its extra power separately, even over residue rings
where binomial factors can themselves vanish.
-/
noncomputable section
namespace Turns.Reversal.Straight.Infinity.Jet
open Finset

variable {K A : Type*} [CommRing K] [CommRing A]

def passive (m : ℕ) (u : Index) (j : Fin 3) : ℕ :=
  if j.val < m then 0 else u (wi j)

def half (m : ℕ) (u : Index) : Extra :=
  fun j => passive m u j / 2

theorem half_active (m : ℕ) (u : Index) : activeCount m (half m u) = 0 := by
  apply sum_eq_zero
  intro j _
  by_cases hj : j.val < m <;> simp [half,passive,hj]

theorem in_window (u : Index) (t : Extra) : t ∈ window (index u t) := by
  rw [window,mem_Iic]
  intro j
  change t j ≤ u 5 + ∑ i, t i
  exact (single_le_sum (f:=t) (fun i _ => Nat.zero_le _) (mem_univ j)).trans
    (Nat.le_add_left _ _)

theorem twice_extra {m : ℕ} {u : Index} {t : Extra} (ha : activeCount m t = 0)
    (hw : ∏ j, phaseWeight m u t j ≠ 0) (j : Fin 3) :
    passive m u j = 2 * t j := by
  by_cases hj : j.val < m
  · have hle : t j ≤ activeCount m t := by
      rw [activeCount]
      simpa only [ite_eq_left hj] using single_le_sum
        (f := fun i : Fin 3 => if i.val < m then t i else 0)
        (fun i _ => Nat.zero_le _) (mem_univ j)
    simp only [passive,ite_eq_left hj]
    omega
  · have hn : phaseWeight m u t j ≠ 0 :=
      fun h => hw (prod_eq_zero (mem_univ j) h)
    rw [passive,ite_eq_right hj]
    by_contra h
    apply hn
    rw [phaseWeight,ite_eq_right hj,ite_eq_right h]

def moment (m : ℕ) (u : Index) (a : K) (d : Exp) (t : Extra) : K :=
  if index u t = d ∧ activeCount m t = 0 then
    ((∏ j, phaseWeight m u t j : ℤ) : K) * a else 0

theorem moment_unique {m : ℕ} {u : Index} {t : Extra} {a : K} {d : Exp}
    (h : moment m u a d t ≠ 0) :
    t = half m u ∧ index u (half m u) = d ∧ ∀ j, Even (passive m u j) := by
  rw [moment] at h
  split at h
  · rename_i hd
    have hw : ∏ j, phaseWeight m u t j ≠ 0 := by
      intro hw
      apply h
      rw [hw,Int.cast_zero,zero_mul]
    have hh := twice_extra hd.2 hw
    have ht : t = half m u := by
      funext j
      rw [half,hh]
      omega
    exact ⟨ht,ht ▸ hd.1,fun j => ⟨t j,by rw [hh,two_mul]⟩⟩
  · exact False.elim (h rfl)

theorem moment_sum (φ : K →+* A) (m n : ℕ) (u : Index) (a : K) (g : Exp → A) :
    (∑ d ∈ top n, φ (∑ t ∈ window d, moment m u a d t) * g d) =
      if index u (half m u) ∈ top n ∧ ∀ j, Even (passive m u j) then
        φ (((∏ j, phaseWeight m u (half m u) j : ℤ) : K) * a) * g (index u (half m u))
      else 0 := by
  split
  · rename_i hh
    rw [sum_eq_single_of_mem (index u (half m u)) hh.1]
    · rw [sum_eq_single_of_mem (half m u) (in_window u _)]
      · rw [moment,ite_eq_left ⟨rfl,half_active _ _⟩]
      · intro t _ ht
        by_contra h
        exact ht (moment_unique h).1
    · intro d _ hd
      have hh : ∑ t ∈ window d, moment m u a d t = 0 := by
        refine sum_eq_zero fun t _ => ?_
        by_contra h
        exact hd (moment_unique h).2.1.symm
      rw [hh,map_zero,zero_mul]
  · rename_i hh
    refine sum_eq_zero fun d hd => ?_
    have hz : ∑ t ∈ window d, moment m u a d t = 0 := by
      refine sum_eq_zero fun t _ => ?_
      by_contra h
      obtain ⟨_,hne,he⟩ := moment_unique h
      exact hh ⟨hne.symm ▸ hd,he⟩
    rw [hz,map_zero,zero_mul]

theorem twice_half {m : ℕ} {u : Index} (he : ∀ j, Even (passive m u j)) (j : Fin 3) :
    2 * half m u j = passive m u j := by
  obtain ⟨b,hb⟩ := he j
  rw [half,hb]
  omega

theorem sum_half {m : ℕ} {u : Index} (he : ∀ j, Even (passive m u j)) :
    2 * ∑ j, half m u j = ∑ j, passive m u j := by
  rw [mul_sum]
  exact sum_congr rfl fun j _ => twice_half he j

theorem index_iff (m n : ℕ) (u : Index) :
    (index u (half m u) ∈ top n ∧ ∀ j, Even (passive m u j)) ↔
    (2*n = 2*(u 0+u 1+u 2+u 5) + ∑ j, passive m u j ∧
      u 3=0 ∧ u 4=0 ∧ ∀ j, Even (passive m u j)) := by
  rw [mem_top]
  change ((u 0 + u 1 + u 2 + (u 5 + ∑ j, half m u j) = n ∧ u 3 + u 4 = 0) ∧ _) ↔ _
  constructor
  · rintro ⟨⟨hn,hu⟩,he⟩
    rw [← sum_half he]
    exact ⟨by omega, by omega, by omega, he⟩
  · rintro ⟨hn,h₃,h₄,he⟩
    rw [← sum_half he] at hn
    exact ⟨⟨by omega, by omega⟩,he⟩


theorem phaseWeight_half {m : ℕ} {u : Index} (he : ∀ j, Even (passive m u j))
    (j : Fin 3) :
    (phaseWeight m u (half m u) j : A) =
      (Nat.choose (passive m u j) (passive m u j / 2) : A) *
        (if j.val < m then if u (vi j) < u (zi j) then (-1:A) else 0 else 1) := by
  by_cases hj : j.val < m
  · simp [phaseWeight,hj,ProjectionMoments.Pole.weight,ProjectionMoments.Pole.sign,
      half,passive,sub_neg]
  · have hp : passive m u j = u (wi j) := ite_eq_right hj
    rw [phaseWeight,ite_eq_right hj,twice_half he,ite_eq_left hp.symm,ite_eq_right hj,
      mul_one,Int.cast_natCast]
    rfl

theorem finite (φ : K →+* A) (p E c r : A) (m n : ℕ) (u : Index) (a : K) :
    (∑ d ∈ top n, φ (∑ t ∈ window d, if index u t = d ∧ activeCount m t = 0 then
      ((∏ j, phaseWeight m u t j : ℤ):K) * a else 0) *
      (p^(d 0)*E^(d 1)*c^(d 2)*(r^2)^(d 5))) =
    if 2*n = 2*(u 0+u 1+u 2+u 5) + ∑ j, passive m u j ∧
        u 3=0 ∧ u 4=0 ∧ (∀ j, Even (passive m u j)) then
      φ a * (p^(u 0)*E^(u 1)*c^(u 2)*(r^2)^(u 5)) * r^(∑ j, passive m u j) *
        (∏ j, (Nat.choose (passive m u j) (passive m u j / 2) : A)) *
        (∏ j : Fin 3, if j.val < m then if u (vi j) < u (zi j) then (-1:A) else 0 else 1)
    else 0 := by
  let g : Exp → A := fun d => p^(d 0)*E^(d 1)*c^(d 2)*(r^2)^(d 5)
  change (∑ d ∈ top n, φ (∑ t ∈ window d, moment m u a d t) * g d) = _
  rw [moment_sum]
  simp only [index_iff]
  split
  · rename_i h
    have he := h.2.2.2
    have hg : g (index u (half m u)) =
        p^(u 0)*E^(u 1)*c^(u 2)*(r^2)^(u 5 + ∑ j, half m u j) := rfl
    rw [map_mul,map_intCast,Int.cast_prod,hg,pow_add,← sum_half he,pow_mul r 2,
      prod_congr rfl (fun j _ => phaseWeight_half (A:=A) he j),prod_mul_distrib]
    ring
  · rfl

end Turns.Reversal.Straight.Infinity.Jet
