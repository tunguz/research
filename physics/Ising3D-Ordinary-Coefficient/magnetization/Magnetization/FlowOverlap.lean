import Ising.Shared.Criticality.InfraredBounds.Definitions
import Magnetization.Cube
import Magnetization.FlowGeometric

/-!
# Overlap of two translated dyadic flows

For an interaction between two scales, bound the smaller flow by its
total absolute mass and the larger one by its pointwise maximum. Two
flows with disjoint supporting cubes have zero interaction. Summing
over the surviving scales gives inverse-distance decay.
-/

namespace Magnetization

open Ising3D Finset

private theorem gamma_bound {L a : ℕ} (ha : 0 < a) (x : ZMod L) :
    |infraGam L a x| ≤ 1 := by
  have H (n : ℕ) (hn : 0 < n) : infraRamp L n x ∈ Set.Icc (0 : ℝ) 1 := by
    unfold infraRamp
    exact ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast min_le_right _ n)⟩
  rw [infraGam, abs_le]
  have h₁ := H a ha
  have h₂ := H (2*a) (by omega)
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

private theorem level_bound {L a : ℕ} (ha : 0 < a) (x : InfraSite L) (i : Fin 3) :
    |infraLevel L a x i| ≤ 1 / (a : ℝ)^2 := by
  have h₀ : 0 < (a : ℝ) := by positivity
  have hb (j : Fin 3) (n : ℕ) (hn : a ≤ n) : |infraBox1 L n (x j)| ≤ 1 / (a : ℝ) := by
    unfold infraBox1
    split
    · rw [abs_of_nonneg (by positivity), ← one_div]
      exact one_div_le_one_div_of_le h₀ (by exact_mod_cast hn)
    · rw [abs_zero]
      positivity
  have h₁ (j : Fin 3) := hb j a le_rfl
  have h₂ (j : Fin 3) := hb j (2*a) (by omega)
  have hg (j : Fin 3) := gamma_bound ha (x j)
  fin_cases i <;> simp [infraLevel, abs_mul, -one_div]
  · rw [show 1 / (a:ℝ)^2 = 1 * (1 / (a:ℝ)) * (1 / (a:ℝ)) by ring]
    gcongr <;> first | apply hg | apply h₁
  · rw [show 1 / (a:ℝ)^2 = 1 / (a:ℝ) * 1 * (1 / (a:ℝ)) by ring]
    gcongr <;> first | apply hg | apply h₁ | apply h₂
  · rw [show 1 / (a:ℝ)^2 = 1 / (a:ℝ) * (1 / (a:ℝ)) * 1 by ring]
    gcongr <;> first | apply hg | apply h₂

private theorem level_support {L a : ℕ} (ha : 0 < a) (x : InfraSite L) (i : Fin 3)
    (hn : infraLevel L a x i ≠ 0) (j : Fin 3) : (x j).val < 2 * a := by
  by_contra! h
  have h₁ : infraBox1 L a (x j) = 0 := by unfold infraBox1; rw [ite_eq_right (by omega)]
  have h₂ : infraBox1 L (2 * a) (x j) = 0 := by unfold infraBox1; rw [ite_eq_right (by omega)]
  have h₃ : infraGam L a (x j) = 0 := by
    have hr (n : ℕ) (h₀ : 0 < n) (hn : n ≤ 2*a) : infraRamp L n (x j) = 1 := by
      rw [infraRamp, min_eq_right (by omega), div_self (by positivity)]
    rw [infraGam, hr a ha (by omega), hr (2*a) (by omega) le_rfl, sub_self]
  apply hn
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;>
    fin_cases i <;> simp [infraLevel, h₁, h₂, h₃]

/-- One translated scale has support of volume at most `(2a)^3`. -/
private theorem level_mass {L a : ℕ} [NeZero L] (ha : 0 < a) (u : InfraSite L) :
    (∑ x : InfraSite L, ∑ i, |infraLevel L a (x-u) i|) ≤ 24 * (a:ℝ) := by
  let A := univ.filter fun x : InfraSite L => ∀ j, ((x-u) j).val < 2*a
  have hc : (A.card : ℝ) ≤ (2 * (a : ℝ)) ^ 3 := by
    let B := Fintype.piFinset (fun _ : Fin 3 => range (2*a))
    have h : A.card ≤ B.card := by
      apply card_le_card_of_injOn (fun x j => ((x-u) j).val)
      · intro x hx
        exact Fintype.mem_piFinset.mpr fun j => mem_range.mpr ((mem_filter.mp hx).2 j)
      · intro x _ y _ he
        have he' : x - u = y - u := funext fun j => ZMod.val_injective L (congrFun he j)
        exact sub_left_injective he'
    simp only [B, Fintype.card_piFinset, card_range, prod_const, card_univ, Fintype.card_fin] at h
    exact_mod_cast h
  calc
    _ = ∑ x ∈ A, ∑ i, |infraLevel L a (x-u) i| := by
      symm
      apply sum_subset (subset_univ _)
      intro x hx h
      refine sum_eq_zero fun i _ => ?_
      have h0 : infraLevel L a (x-u) i = 0 :=
        Classical.byContradiction fun hn => h (mem_filter.mpr ⟨hx, level_support ha _ _ hn⟩)
      rw [h0, abs_zero]
    _ ≤ ∑ _x ∈ A, ∑ _i : Fin 3, 1 / (a:ℝ)^2 :=
      sum_le_sum fun x _ => sum_le_sum fun i _ => level_bound ha _ _
    _ = (A.card : ℝ) * (3 * (1 / (a:ℝ)^2)) := by simp
    _ ≤ (2 * (a : ℝ)) ^ 3 * (3 * (1 / (a:ℝ)^2)) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by
      have h : (0:ℝ) < a := by positivity
      field_simp
      ring

private theorem pair_mass {L a b : ℕ} [NeZero L] (ha : 0 < a) (hb : 0 < b)
    (u v : InfraSite L) :
    (∑ x : InfraSite L, ∑ i, infraLevel L a (x-u) i * infraLevel L b (x-v) i) ≤
      24 * (a : ℝ) / (b : ℝ)^2 := by
  calc
    _ ≤ (∑ x : InfraSite L, ∑ i, |infraLevel L a (x-u) i|) * (1 / (b:ℝ)^2) := by
      simp only [sum_mul]
      refine sum_le_sum fun x _ => sum_le_sum fun i _ => ?_
      apply (le_abs_self _).trans
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (level_bound hb _ _) (abs_nonneg _)
    _ ≤ 24 * (a : ℝ) * (1 / (b:ℝ)^2) :=
      mul_le_mul_of_nonneg_right (level_mass ha u) (by positivity)
    _ = _ := by ring

/-- If the two supporting boxes intersect, the displacement cannot wrap:
`u` and `v` belong to a cube of radius strictly less than a quarter period. -/
private theorem close_of_intersection {L R m : ℕ} [NeZero L] (hR : 4 * R < L)
    {u v : Fin 3 → ℤ} (hu : u ∈ Magnetization.cube R) (hv : v ∈ Magnetization.cube R)
    {x : InfraSite L}
    (h₁ : ∀ i, ((x - infraEmbed L u) i).val < m)
    (h₂ : ∀ i, ((x - infraEmbed L v) i).val < m) :
    dist u v ≤ (m : ℝ) := by
  rw [dist_eq_norm, ← cube_mem_norm, cube_mem]
  intro i
  have hu' := cube_mem.mp hu i
  have hv' := cube_mem.mp hv i
  rw [Pi.sub_apply]
  by_cases hm : 2 * R ≤ m
  · omega
  let a := ((x - infraEmbed L u) i).val
  let b := ((x - infraEmbed L v) i).val
  have ha : a < m := h₁ i
  have hb : b < m := h₂ i
  have he : (((a : ℤ) + u i : ℤ) : ZMod L) = (((b : ℤ) + v i : ℤ) : ZMod L) := by
    simp only [a, b, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val,
      Pi.sub_apply, infraEmbed, sub_add_cancel]
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ L).mp he
  have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
  omega

private theorem far_pair_zero {L a b c R : ℕ} [NeZero L]
    (hR : 4 * R < L) {u v : Fin 3 → ℤ}
    (hu : u ∈ Magnetization.cube R) (hv : v ∈ Magnetization.cube R)
    (ha : 0 < a) (hb : 0 < b) (hac : a ≤ c) (hbc : b ≤ c)
    (hd : 2 * (c:ℝ) < dist u v) :
    (∑ x : InfraSite L, ∑ i, infraLevel L a (x - infraEmbed L u) i *
      infraLevel L b (x - infraEmbed L v) i) = 0 := by
  refine sum_eq_zero fun x _ => sum_eq_zero fun i _ => ?_
  by_contra hn
  obtain ⟨hu',hv'⟩ := mul_ne_zero_iff.mp hn
  have hu'' (j) := (level_support ha _ _ hu' j).trans_le (Nat.mul_le_mul_left 2 hac)
  have hv'' (j) := (level_support hb _ _ hv' j).trans_le (Nat.mul_le_mul_left 2 hbc)
  have hs := close_of_intersection hR hu hv hu'' hv''
  push_cast at hs
  exact hd.not_ge hs

/-- Two unit-source flows on a dyadic torus have overlap bounded uniformly
in the torus size. The estimate uses only the supporting boxes of the levels
and remains valid for any number of levels. -/
theorem flow_overlap {L k R : ℕ} [NeZero L] (_hL : L = 2^k) (hR : 4*R < L)
    {u v : Fin 3 → ℤ} (hu : u ∈ Magnetization.cube R) (hv : v ∈ Magnetization.cube R) :
    (∑ x : InfraSite L, ∑ i : Fin 3, infraFlow L 1 k (x - infraEmbed L u) i *
      infraFlow L 1 k (x - infraEmbed L v) i) ≤ 10000 / (1 + dist u v) := by
  let f (j l : ℕ) := ∑ x : InfraSite L, ∑ i : Fin 3,
    infraLevel L (2^j) (x - infraEmbed L u) i * infraLevel L (2^l) (x - infraEmbed L v) i
  have he : (∑ x : InfraSite L, ∑ i : Fin 3, infraFlow L 1 k (x - infraEmbed L u) i *
      infraFlow L 1 k (x - infraEmbed L v) i) = ∑ j ∈ range k, ∑ l ∈ range k, f j l := by
    have hs := Finset.sum_comm (s := (univ : Finset (InfraSite L)) ×ˢ (univ : Finset (Fin 3)))
      (t := range k ×ˢ range k)
      (f := fun p q => infraLevel L (2^q.1) (p.1 - infraEmbed L u) p.2 *
        infraLevel L (2^q.2) (p.1 - infraEmbed L v) p.2)
    simp only [sum_product] at hs
    simp only [infraFlow, Nat.mul_one, sum_mul]
    simp only [mul_sum]
    exact hs
  rw [he]
  apply flow_geom dist_nonneg
  · intro j _ l _
    rcases le_total j l with h | h
    · rw [min_eq_left h, max_eq_right h]
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using
        pair_mass (a := 2^j) (b := 2^l) (by positivity) (by positivity)
          (infraEmbed L u) (infraEmbed L v)
    · rw [min_eq_right h, max_eq_left h]
      unfold f
      simp only [mul_comm (infraLevel L (2^j) _ _)]
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using
        pair_mass (a := 2^l) (b := 2^j) (by positivity) (by positivity)
          (infraEmbed L v) (infraEmbed L u)
  · intro j _ l _ hd
    apply far_pair_zero (a := 2^j) (b := 2^l) (c := 2 ^ max j l) hR hu hv
      (by positivity) (by positivity)
      (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
      (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hd

end Magnetization
