import Turns.ReversalMixedSamples

/-!
# From measured sums to finite simultaneous approximations

At precision 3ⁿ each of finitely many points eventually gives a
vanishing partial sum. The index cutoffs are chosen jointly. No
interchange of the parameter limit with a principal part is assumed.
-/
noncomputable section
namespace Turns.ReversalMixed.Implicit
open Polynomial Reversal.Poles Filter Topology

variable {R k : Type*} [CommRing R] [Field k]

abbrev Chart (R : Type*) [CommRing R] := Triple ℕ → Tri R

def total (F : Chart R) (E r l : R) (S : Finset (Triple ℕ)) : Tri R :=
  ∑ i ∈ S, const (weight E r l i)*F i

def higher (F : Chart R) (E r l : R) (S : Finset (Triple ℕ)) : Tri R :=
  ∑ i ∈ S, if i.2.1 = 0 then 0 else const (E^i.1*(r^(i.2.1-1)*l^i.2.2))*F i

lemma total_split (F : Chart R) (E r l : R) (S : Finset (Triple ℕ)) :
    total F E 0 l S + const r * higher F E r l S = total F E r l S := by
  rw [total,higher,total,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  rintro ⟨i,j,k⟩ _
  cases j with
  | zero => simp [weight]
  | succ j =>
    simp only [weight,pow_succ',zero_mul,mul_zero,Nat.succ_ne_zero,ite_false,
      Nat.add_sub_cancel,const,map_zero,map_mul,zero_add]
    ring

lemma red_total (φ : R →+* k) (F : Chart R) {E r l : R}
    (hE : φ E = 0) (hr : φ r = 0) (hl : φ l = 0)
    (S : Finset (Triple ℕ)) (h : (0,0,0) ∈ S) :
    red φ (total F E r l S) = red φ (F (0,0,0)) := by
  rw [total,map_sum,Finset.sum_eq_single_of_mem _ h]
  · simp [weight,const]
  rintro ⟨i,j,k⟩ _ hne
  rw [map_mul,red_const φ,zero_mul]
  simp only [weight,map_mul,map_pow,hE,hr,hl]
  by_cases hi : i = 0
  · by_cases hj : j = 0
    · have hk : k ≠ 0 := fun hk => hne (by simp [hi,hj,hk])
      simp [hk]
    · simp [hj]
  · simp [hi]

lemma red_higher (φ : R →+* k) (F : Chart R) {E r l : R}
    (hE : φ E = 0) (hr : φ r = 0) (hl : φ l = 0)
    (S : Finset (Triple ℕ)) (h : (0,1,0) ∈ S) :
    red φ (higher F E r l S) = red φ (F (0,1,0)) := by
  rw [higher,map_sum,Finset.sum_eq_single_of_mem _ h]
  · simp [const]
  rintro ⟨i,j,k⟩ _ hne
  cases j with
  | zero => simp
  | succ j =>
    simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
    rw [map_mul,red_const φ,zero_mul]
    simp only [map_mul,map_pow,hE,hr,hl]
    by_cases hi : i = 0
    · by_cases hj : j = 0
      · have hk : k ≠ 0 := fun hk => hne (by simp [hi,hj,hk])
        simp [hk]
      · simp [hj]
    · simp [hi]

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CharZero K]

abbrev precision (K : Type*) [NormedField K] [IsUltrametricDist K] (n : ℕ) :=
  Ideal.span {(3:integers K)} ^ n

theorem sum_small {f : Triple ℕ → integers K} (n : ℕ)
    (hf : HasSum (fun i => (integers K).subtype (f i)) 0) :
    ∀ᶠ S : Finset (Triple ℕ) in atTop, ∑ i ∈ S, f i ∈ precision K n := by
  have h3 : (3:K)^n ≠ 0 := pow_ne_zero _ (by norm_num)
  have ht : Tendsto (fun S : Finset (Triple ℕ) => ∑ i ∈ S, (integers K).subtype (f i))
      atTop (𝓝 0) := hf
  filter_upwards [Metric.tendsto_nhds.mp ht _ (norm_pos_iff.mpr h3)] with S hS
  let a := ∑ i ∈ S, f i
  rw [dist_zero_right,← map_sum] at hS
  have hv : ‖(a:K)/(3:K)^n‖ ≤ 1 := by
    rw [norm_div]
    exact (div_le_one (norm_pos_iff.mpr h3)).mpr hS.le
  rw [precision,Ideal.span_singleton_pow]
  refine Ideal.mem_span_singleton.mpr ⟨⟨_,hv⟩,?_⟩
  apply (integers K).subtype_injective
  rw [map_mul,map_pow,map_ofNat]
  exact (mul_div_cancel₀ _ h3).symm

theorem Sums.eventually {E r l x y z : integers K} {n : ℕ}
    {f : Triple ℕ → integers K → integers K → integers K → integers K}
    {F : Chart (integers K)} {s : Set (Triple (integers K))}
    (h : Sums E r l f x y z) (ha : ∀ i, Approx (precision K n) s (f i) (F i))
    (hs : (x,y,z) ∈ s) :
    ∀ᶠ S : Finset (Triple ℕ) in atTop, subst x y z (total F E r l S) ∈ precision K n := by
  filter_upwards [sum_small (f := fun i => weight E r l i * f i x y z) n h] with S hS
  rw [total,map_sum]
  apply ((precision K n).sub_mem_iff_left hS).mp
  rw [← Finset.sum_sub_distrib]
  apply Ideal.sum_mem
  intro i _
  rw [map_mul,subst_const,← mul_sub]
  exact (precision K n).mul_mem_left _ (ha i x y z hs)

end Turns.ReversalMixed.Implicit
